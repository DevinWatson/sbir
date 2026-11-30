#!/usr/bin/env python3
"""
Cross-file structural duplicate-lemma miner for a built Lean 4 project.

Scans every `Development/**/*.lean` file that has a matching `.olean`, extracts
`theorem` / `lemma` declarations (private ones included), fingerprints their
statements and proofs, and groups repeats that span at least two files.

This is a TEXTUAL analysis. It reads source tokens, not elaborated terms, so a
cluster is a refactoring candidate and not a proof that factoring is possible.

Fingerprints (comments removed, local names renamed by first occurrence):
  exact        same statement and same proof tokens
  same_proof   same proof tokens, different statement
  skeleton     same token shape once every identifier and numeral is erased
  near         proof-token 5-gram Jaccard >= --threshold against the cluster seed

The project directory is `$COMMUNITY_RH_DIR`, or `../grh-simplify/community-rh`
next to this repository. Nothing is written inside it.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
from collections import defaultdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PROJECT = REPO_ROOT.parent / "grh-simplify" / "community-rh"
DEFAULT_OUT = REPO_ROOT / "spine_bench" / "deep_rewrite" / "duplicate_clusters_report.json"

MODIFIERS = r"(?:(?:private|protected|public|noncomputable|nonrec|local|scoped)\s+)*"
DECL_RE = re.compile(rf"^(?:@\[[^\]]*\]\s*)*({MODIFIERS})(theorem|lemma)\s+([^\s({{\[:]+)")
COMMAND_RE = re.compile(
    rf"^(?:@\[|{MODIFIERS}(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|"
    r"example|axiom|opaque)\b|(?:end|namespace|section|open|variable|universe|set_option|"
    r"attribute|omit|include|macro|syntax|notation|elab|mutual|deriving)\b|"
    r"(?:public\s+|noncomputable\s+)section\b|open\b|#)"
)
TOKEN_RE = re.compile(
    r"\"(?:\\.|[^\"\\])*\""
    r"|[^\W\d](?:[\w'!?₀-₉ₐ-ₜ]|\.(?=[^\W\d]))*"
    r"|\d+"
    r"|:=|=>|<;>|<\|>|<\||\|>|::"
    r"|\S"
)
KEYWORDS = frozenset("""
theorem lemma by fun intro intros exact refine apply have let obtain rcases rintro
simp simpa simp_all rw erw rwa calc show suffices induction cases constructor use
omega ring ring_nf linarith nlinarith norm_num positivity field_simp decide trivial
rfl at with using only if then else match from this classical letI haveI set unfold
change convert congr ext funext specialize replace by_cases by_contra push_neg
contrapose exfalso left right assumption aesop grind tauto abel group norm_cast
push_cast exact_mod_cast gcongr filter_upwards subst clear revert generalize in do
return forall exists Type Prop Sort first repeat all_goals any_goals case next sorry
""".split())
BINDER_INTRO = re.compile(
    r"\b(?:intro|intros|rintro|fun|λ|∀|∃|obtain|rcases|have|let|set|haveI|letI)\b"
)


def strip_comments(text: str) -> str:
    """Blank out `--` and nested `/- -/` comments, keeping line numbers."""
    out: list[str] = []
    i, depth, n = 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif depth and two == "-/":
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def split_statement(tokens: list[str]) -> int:
    """Index of the `:=` that starts the proof (bracket depth 0, not a `let`)."""
    depth, pending_let = 0, 0
    for i, t in enumerate(tokens):
        if t in "([{⟨⦃":
            depth += 1
        elif t in ")]}⟩⦄":
            depth -= 1
        elif depth == 0 and t in ("let", "letI", "haveI", "have"):
            pending_let += 1
        elif depth == 0 and t == ":=":
            if pending_let:
                pending_let -= 1
            else:
                return i
        elif depth == 0 and t == "|" and i + 1 < len(tokens):
            # equation-style proof; `|x|` inside statements is rare at depth 0
            if "=>" in tokens[i + 1:i + 8]:
                return i
    return len(tokens)


def local_names(source: str) -> set[str]:
    """Heuristic set of names bound inside a declaration."""
    names: set[str] = set()
    for group in re.findall(r"[({\[⦃]\s*([^():{}\[\]⦃⦄]+?)\s:(?!=)", source):
        names.update(group.split())
    for m in BINDER_INTRO.finditer(source):
        tail = source[m.end():].split("\n", 1)[0]
        tail = re.split(r":=|:|=>|↦|,| by | at | with ", tail, maxsplit=1)[0]
        names.update(re.findall(r"[^\W\d][\w'₀-₉ₐ-ₜ]*", tail))
    for group in re.findall(r"\bwith\s+((?:[^\W\d][\w']*\s+)*[^\W\d][\w']*)\s*(?:=>|$)", source, re.M):
        names.update(group.split())
    return names - KEYWORDS


def alpha(tokens: list[str], bound: set[str], table: dict[str, str]) -> list[str]:
    out = []
    for t in tokens:
        head, dot, rest = t.partition(".")
        if head in bound:
            canon = table.setdefault(head, f"v{len(table)}")
            out.append(canon + dot + rest)
        else:
            out.append(t)
    return out


def skeleton(tokens: list[str]) -> list[str]:
    out = []
    for t in tokens:
        if t in KEYWORDS:
            out.append(t)
        elif t[0].isdigit():
            out.append("N")
        elif t[0].isalpha() or t[0] == "_":
            out.append("I")
        else:
            out.append(t)
    return out


def digest(tokens: list[str]) -> str:
    return hashlib.sha1("\x1f".join(tokens).encode()).hexdigest()


def extract(path: Path, rel: str) -> list[dict]:
    raw_lines = path.read_text(encoding="utf-8").splitlines()
    lines = strip_comments("\n".join(raw_lines)).split("\n")
    decls = []
    i = 0
    while i < len(lines):
        m = DECL_RE.match(lines[i])
        if not m:
            i += 1
            continue
        j = i + 1
        while j < len(lines) and not COMMAND_RE.match(lines[j]):
            j += 1
        end = j
        while end > i + 1 and not lines[end - 1].strip():
            end -= 1
        source = "\n".join(lines[i:end])
        tokens = TOKEN_RE.findall(source[m.start(3) + len(m.group(3)):])
        cut = split_statement(tokens)
        bound = local_names(source)
        table: dict[str, str] = {}
        stmt = alpha(tokens[:cut], bound, table)
        body = alpha(tokens[cut:], bound, table)
        proof_lines = sum(1 for ln in lines[i:end] if ln.strip())
        body_only_table: dict[str, str] = {}
        body_alone = alpha(tokens[cut:], bound, body_only_table)
        decls.append({
            "file": rel,
            "name": m.group(3),
            "private": "private" in m.group(1),
            "line": i + 1,
            "lines": proof_lines,
            "stmt_lines": max(1, source.split(":=", 1)[0].count("\n") + 1),
            "proof_tokens": len(body),
            "exact": digest(stmt + body),
            "same_proof": digest(body_alone),
            "skeleton": digest(skeleton(stmt) + skeleton(body)),
            "stmt_hash": digest(stmt),
            "shingles": frozenset(
                int.from_bytes(hashlib.blake2b(
                    "".join(body_alone[k:k + 5]).encode(), digest_size=8).digest(), "big")
                for k in range(max(0, len(body_alone) - 4))
            ),
        })
        i = j
    return decls


def minhash_candidates(decls: list[dict], ids: list[int]) -> dict[int, set[int]]:
    """One-permutation MinHash (64 bins, 16 LSH bands of 4); reproducible."""
    buckets: dict[tuple, list[int]] = defaultdict(list)
    for i in ids:
        bins: list[int | None] = [None] * 64
        for h in decls[i]["shingles"]:
            slot = h >> 58
            if bins[slot] is None or h < bins[slot]:
                bins[slot] = h
        # densify: an empty bin borrows the next filled one
        filled = [next(bins[(k + s) % 64] for s in range(64) if bins[(k + s) % 64] is not None)
                  for k in range(64)]
        for band in range(16):
            buckets[(band, tuple(filled[4 * band:4 * band + 4]))].append(i)
    neigh: dict[int, set[int]] = defaultdict(set)
    for members in buckets.values():
        for a in members:
            neigh[a].update(members)
    return neigh


def jaccard(a: frozenset, b: frozenset) -> float:
    union = len(a | b)
    return len(a & b) / union if union else 0.0


def describe(kind: str, members: list[dict], similarity: float) -> dict:
    members = sorted(members, key=lambda d: (-d["lines"], d["file"], d["line"]))
    total = sum(d["lines"] for d in members)
    keep = members[0]
    identical_statement = len({d["stmt_hash"] for d in members}) == 1
    if kind == "exact":
        # keep one copy; every other copy disappears behind an import
        recoverable = total - keep["lines"]
        action = "keep one copy in a shared module and import it"
    else:
        # one shared lemma plus a thin instantiation (statement + 2 lines) each
        wrappers = sum(d["stmt_lines"] + 2 for d in members)
        recoverable = int((total - keep["lines"] - wrappers) * similarity)
        action = "factor into one parameterized lemma; keep thin instantiations"
    return {
        "kind": kind,
        "members": len(members),
        "files": sorted({d["file"] for d in members}),
        "min_similarity_to_seed": round(similarity, 3),
        "identical_statement": identical_statement,
        "total_lines": total,
        "estimated_recoverable_lines": max(0, recoverable),
        "suggested_action": action,
        "declarations": [
            {k: d[k] for k in ("name", "file", "line", "lines", "private")} for d in members
        ],
    }


def cluster(decls: list[dict], threshold: float) -> list[dict]:
    used: set[int] = set()
    clusters: list[dict] = []
    for kind in ("exact", "same_proof", "skeleton"):
        groups: dict[str, list[int]] = defaultdict(list)
        for i, d in enumerate(decls):
            if i not in used:
                groups[d[kind]].append(i)
        for ids in groups.values():
            if len({decls[i]["file"] for i in ids}) < 2:
                continue
            seed = decls[ids[0]]["shingles"]
            sim = min(jaccard(seed, decls[i]["shingles"]) for i in ids)
            if kind == "skeleton":
                sim = max(sim, 0.5)  # same shape, identifiers differ
            elif kind == "exact":
                sim = 1.0
            clusters.append(describe(kind, [decls[i] for i in ids], sim))
            used.update(ids)
    rest = [i for i, d in enumerate(decls) if i not in used and d["shingles"]]
    neigh = minhash_candidates(decls, rest)
    for i in sorted(rest, key=lambda k: (-decls[k]["lines"], decls[k]["file"], decls[k]["line"])):
        if i in used:
            continue
        scored = [
            (j, jaccard(decls[i]["shingles"], decls[j]["shingles"]))
            for j in sorted(neigh[i]) if j != i and j not in used
        ]
        close = [(j, s) for j, s in scored if s >= threshold]
        ids = [i] + [j for j, _ in close]
        if len({decls[k]["file"] for k in ids}) < 2:
            continue
        clusters.append(describe("near", [decls[k] for k in ids], min(s for _, s in close)))
        used.update(ids)
    clusters.sort(key=lambda c: (-c["estimated_recoverable_lines"], c["files"]))
    return clusters


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--project", type=Path,
                    default=Path(os.environ.get("COMMUNITY_RH_DIR", str(DEFAULT_PROJECT))))
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--min-lines", type=int, default=8)
    ap.add_argument("--threshold", type=float, default=0.75)
    ap.add_argument("--top", type=int, default=25)
    args = ap.parse_args()

    src = args.project / "src"
    olean_root = args.project / ".lake" / "build" / "lib" / "lean"
    all_files = sorted((src / "Development").rglob("*.lean"))
    built = [p for p in all_files if (olean_root / p.relative_to(src).with_suffix(".olean")).exists()]
    if not built:
        raise SystemExit("no built Development/ files found; set COMMUNITY_RH_DIR or --project")

    decls: list[dict] = []
    total_lines = 0
    for p in built:
        total_lines += len(p.read_text(encoding="utf-8").splitlines())
        decls.extend(extract(p, p.relative_to(src).as_posix()))
    eligible = [d for d in decls if d["lines"] >= args.min_lines and d["proof_tokens"] >= 30]
    clusters = cluster(eligible, args.threshold)

    by_kind: dict[str, dict] = {}
    for c in clusters:
        slot = by_kind.setdefault(c["kind"], {"clusters": 0, "declarations": 0, "recoverable_lines": 0})
        slot["clusters"] += 1
        slot["declarations"] += c["members"]
        slot["recoverable_lines"] += c["estimated_recoverable_lines"]

    report = {
        "method": "textual token fingerprints; estimates are heuristic, not verified refactorings",
        "parameters": {"min_lines": args.min_lines, "near_threshold": args.threshold},
        "olean_files_present": len(list((olean_root / "Development").rglob("*.olean"))),
        "lean_files_present": len(all_files),
        "lean_files_scanned": len(built),
        "lean_files_skipped_no_olean": len(all_files) - len(built),
        "lines_scanned": total_lines,
        "theorem_lemma_decls": len(decls),
        "decls_eligible": len(eligible),
        "decls_below_size_floor": len(decls) - len(eligible),
        "cross_file_clusters": len(clusters),
        "estimated_recoverable_lines_all_clusters": sum(c["estimated_recoverable_lines"] for c in clusters),
        "by_kind": by_kind,
        "top_clusters": clusters[:args.top],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "top_clusters"}, indent=2))
    for rank, c in enumerate(report["top_clusters"], 1):
        d = c["declarations"][0]
        print(f"{rank:2d}. {c['kind']:10s} n={c['members']:3d} files={len(c['files']):3d} "
              f"rec={c['estimated_recoverable_lines']:5d} sim={c['min_similarity_to_seed']} "
              f"{d['name']} ({d['file'].rsplit('/', 1)[-1]})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
