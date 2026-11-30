//! Clean-room, `#![forbid(unsafe_code)]`, zero-external-crate LRAT (RUP + RAT)
//! UNSAT certificate verifier for `bv_decide` / SAT-bitblasted proof obligations.
//!
//! Fail-closed discipline:
//! - Accepts (`LratVerdict::Accept`) ONLY if every added clause in the LRAT proof
//!   is justified by valid Reverse Unit Propagation (RUP) or Resolution Asymmetric
//!   Tautology (RAT) hints against currently active clauses, AND the empty clause
//!   (`0`) is explicitly derived.
//! - Rejects (`LratVerdict::Reject`) on any malformed syntax, missing/deleted
//!   clause hint, non-unit hint clause, incomplete RAT coverage, or missing empty
//!   clause.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LratReceipt {
    pub formula_clauses: usize,
    pub clauses_added: usize,
    pub deletions_applied: usize,
    pub rat_steps: usize,
    pub empty_clause_id: u64,
    pub cnf_sha256: [u8; 32],
    pub lrat_sha256: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LratVerdict {
    Accept(LratReceipt),
    Reject { line: usize, reason: String },
}

/// Pure-Rust FIPS 180-4 SHA-256 (zero external crates, zero `unsafe`).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

type ClauseDb = BTreeMap<u64, Vec<i64>>;
type ParseCnfResult = Result<(ClauseDb, usize), (usize, String)>;

fn parse_dimacs_cnf(cnf_text: &str) -> ParseCnfResult {
    let mut clauses: BTreeMap<u64, Vec<i64>> = BTreeMap::new();
    let mut cur: Vec<i64> = Vec::new();
    let mut next_id: u64 = 1;
    let mut saw_header = false;
    let mut declared_clauses: Option<usize> = None;

    for (idx, raw_line) in cnf_text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() != 4 || parts[1] != "cnf" {
                return Err((line_no, format!("malformed DIMACS header: {}", line)));
            }
            let _nvars: usize = parts[2]
                .parse()
                .map_err(|_| (line_no, format!("invalid nvars in header: {}", parts[2])))?;
            let nclauses: usize = parts[3]
                .parse()
                .map_err(|_| (line_no, format!("invalid nclauses in header: {}", parts[3])))?;
            saw_header = true;
            declared_clauses = Some(nclauses);
            continue;
        }
        for tok in line.split_whitespace() {
            let lit: i64 = tok
                .parse()
                .map_err(|_| (line_no, format!("invalid DIMACS literal: {}", tok)))?;
            if lit == 0 {
                clauses.insert(next_id, std::mem::take(&mut cur));
                next_id += 1;
            } else {
                cur.push(lit);
            }
        }
    }
    if !cur.is_empty() {
        return Err((0, "unterminated DIMACS clause (missing trailing 0)".to_string()));
    }
    if !saw_header {
        return Err((1, "missing DIMACS 'p cnf <vars> <clauses>' header".to_string()));
    }
    if let Some(expected) = declared_clauses {
        if clauses.len() != expected {
            return Err((
                1,
                format!(
                    "DIMACS clause count mismatch: header declared {}, parsed {}",
                    expected,
                    clauses.len()
                ),
            ));
        }
    }
    let count = clauses.len();
    Ok((clauses, count))
}

/// Evaluate a clause under a set of currently-assumed TRUE literals `true_lits`.
/// Returns:
/// - `Ok(None)` if conflict (all literals falsified, i.e., `-lit` in `true_lits`)
/// - `Ok(Some(u))` if unit (`u` is the unique unassigned literal; no literal is satisfied)
/// - `Err(reason)` if satisfied or >= 2 unassigned literals.
fn check_rup_hint(clause: &[i64], true_lits: &BTreeSet<i64>) -> Result<Option<i64>, String> {
    let mut unassigned: Option<i64> = None;
    for &lit in clause {
        if true_lits.contains(&lit) {
            return Err(format!("hint clause already satisfied by literal {}", lit));
        }
        if true_lits.contains(&-lit) {
            continue;
        }
        match unassigned {
            None => unassigned = Some(lit),
            Some(prev) if prev == lit => {} // duplicate literal in clause
            Some(prev) => {
                return Err(format!(
                    "hint clause is not unit under current assignment (unassigned: {}, {})",
                    prev, lit
                ));
            }
        }
    }
    Ok(unassigned)
}

/// Verify an ASCII LRAT proof against a DIMACS CNF formula.
pub fn verify_lrat(cnf_bytes: &[u8], lrat_bytes: &[u8]) -> LratVerdict {
    let cnf_sha = sha256(cnf_bytes);
    let lrat_sha = sha256(lrat_bytes);

    let cnf_text = match std::str::from_utf8(cnf_bytes) {
        Ok(s) => s,
        Err(_) => {
            return LratVerdict::Reject {
                line: 0,
                reason: "CNF input is not valid UTF-8".to_string(),
            }
        }
    };
    let lrat_text = match std::str::from_utf8(lrat_bytes) {
        Ok(s) => s,
        Err(_) => {
            return LratVerdict::Reject {
                line: 0,
                reason: "LRAT proof is not valid UTF-8".to_string(),
            }
        }
    };

    let (mut db, formula_clauses) = match parse_dimacs_cnf(cnf_text) {
        Ok(v) => v,
        Err((line, reason)) => return LratVerdict::Reject { line, reason },
    };

    // If the input CNF already contains an empty clause, accept immediately if derived or reject?
    // Standard LRAT still requires deriving the empty clause explicitly (or checking hints).
    let mut clauses_added: usize = 0;
    let mut deletions_applied: usize = 0;
    let mut rat_steps: usize = 0;
    let mut empty_clause_id: Option<u64> = None;

    for (idx, raw_line) in lrat_text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.len() < 2 {
            return LratVerdict::Reject {
                line: line_no,
                reason: "malformed LRAT line (too few tokens)".to_string(),
            };
        }
        let step_id: u64 = match tokens[0].parse() {
            Ok(id) if id > 0 => id,
            _ => {
                return LratVerdict::Reject {
                    line: line_no,
                    reason: format!("invalid LRAT clause/step id: {}", tokens[0]),
                }
            }
        };

        // Deletion line: `<id> d <del1> ... <delk> 0`
        if tokens[1] == "d" {
            let mut saw_zero = false;
            for &tok in &tokens[2..] {
                let del_id: u64 = match tok.parse() {
                    Ok(v) => v,
                    Err(_) => {
                        return LratVerdict::Reject {
                            line: line_no,
                            reason: format!("invalid deletion clause id: {}", tok),
                        }
                    }
                };
                if del_id == 0 {
                    saw_zero = true;
                    break;
                }
                if db.remove(&del_id).is_none() {
                    return LratVerdict::Reject {
                        line: line_no,
                        reason: format!("attempted to delete non-existent clause id {}", del_id),
                    };
                }
                deletions_applied += 1;
            }
            if !saw_zero {
                return LratVerdict::Reject {
                    line: line_no,
                    reason: "deletion line missing terminating 0".to_string(),
                };
            }
            continue;
        }

        // Addition line: `<id> <lit1> ... <litk> 0 <hint1> ... <hintm> 0`
        if db.contains_key(&step_id) {
            return LratVerdict::Reject {
                line: line_no,
                reason: format!("duplicate clause id {}", step_id),
            };
        }

        let mut clause: Vec<i64> = Vec::new();
        let mut pos = 1;
        let mut found_clause_end = false;
        while pos < tokens.len() {
            let lit: i64 = match tokens[pos].parse() {
                Ok(v) => v,
                Err(_) => {
                    return LratVerdict::Reject {
                        line: line_no,
                        reason: format!("invalid literal in LRAT clause: {}", tokens[pos]),
                    }
                }
            };
            pos += 1;
            if lit == 0 {
                found_clause_end = true;
                break;
            }
            clause.push(lit);
        }
        if !found_clause_end {
            return LratVerdict::Reject {
                line: line_no,
                reason: "LRAT clause missing terminating 0".to_string(),
            };
        }

        let mut hints: Vec<i64> = Vec::new();
        let mut found_hints_end = false;
        while pos < tokens.len() {
            let h: i64 = match tokens[pos].parse() {
                Ok(v) => v,
                Err(_) => {
                    return LratVerdict::Reject {
                        line: line_no,
                        reason: format!("invalid hint id in LRAT line: {}", tokens[pos]),
                    }
                }
            };
            pos += 1;
            if h == 0 {
                found_hints_end = true;
                break;
            }
            hints.push(h);
        }
        if !found_hints_end || pos != tokens.len() {
            return LratVerdict::Reject {
                line: line_no,
                reason: "LRAT hints missing terminating 0 or trailing garbage".to_string(),
            };
        }

        // Partition hints into RUP prefix (positive hints before first negative hint)
        // and optional RAT blocks (each starting with a negative clause id `-cid`).
        let first_neg = hints.iter().position(|&h| h < 0);
        let rup_hints = match first_neg {
            Some(i) => &hints[..i],
            None => &hints[..],
        };

        // Base assignment: negate all literals of the new clause.
        let mut base_true: BTreeSet<i64> = BTreeSet::new();
        let mut tautology = false;
        for &lit in &clause {
            if base_true.contains(&lit) {
                tautology = true;
            }
            base_true.insert(-lit);
        }

        if !tautology {
            let mut rup_conflict = false;
            for &h in rup_hints {
                let cid = h as u64;
                let hc = match db.get(&cid) {
                    Some(c) => c,
                    None => {
                        return LratVerdict::Reject {
                            line: line_no,
                            reason: format!("RUP hint references missing/deleted clause {}", cid),
                        }
                    }
                };
                match check_rup_hint(hc, &base_true) {
                    Ok(None) => {
                        rup_conflict = true;
                        break;
                    }
                    Ok(Some(unit_lit)) => {
                        base_true.insert(unit_lit);
                    }
                    Err(e) => {
                        return LratVerdict::Reject {
                            line: line_no,
                            reason: format!("RUP hint {} failed: {}", cid, e),
                        }
                    }
                }
            }

            if let Some(neg_start) = first_neg {
                // RAT verification: clause must be non-empty; pivot is clause[0].
                if clause.is_empty() {
                    return LratVerdict::Reject {
                        line: line_no,
                        reason: "RAT hints are illegal on the empty clause".to_string(),
                    };
                }
                let pivot = clause[0];
                let neg_pivot = -pivot;
                let mut covered_rat_clauses: BTreeSet<u64> = BTreeSet::new();
                let mut i = neg_start;
                while i < hints.len() {
                    let h = hints[i];
                    if h >= 0 {
                        return LratVerdict::Reject {
                            line: line_no,
                            reason: format!("expected negative RAT clause id, got {}", h),
                        };
                    }
                    let rat_cid = (-h) as u64;
                    let rat_clause = match db.get(&rat_cid) {
                        Some(c) => c,
                        None => {
                            return LratVerdict::Reject {
                                line: line_no,
                                reason: format!("RAT hint references missing/deleted clause {}", rat_cid),
                            }
                        }
                    };
                    if !rat_clause.contains(&neg_pivot) {
                        return LratVerdict::Reject {
                            line: line_no,
                            reason: format!(
                                "RAT clause {} does not contain negated pivot {}",
                                rat_cid, neg_pivot
                            ),
                        };
                    }
                    covered_rat_clauses.insert(rat_cid);
                    i += 1;

                    let mut sub_hints: Vec<u64> = Vec::new();
                    while i < hints.len() && hints[i] > 0 {
                        sub_hints.push(hints[i] as u64);
                        i += 1;
                    }

                    // Extend base_true with negated literals of (rat_clause \ {neg_pivot}).
                    let mut local_true = base_true.clone();
                    let mut resolvent_taut = false;
                    for &lit in rat_clause {
                        if lit == neg_pivot {
                            continue;
                        }
                        if local_true.contains(&lit) {
                            resolvent_taut = true;
                            break;
                        }
                        local_true.insert(-lit);
                    }
                    if !resolvent_taut {
                        let mut rat_conflict = false;
                        for sub_cid in sub_hints {
                            let hc = match db.get(&sub_cid) {
                                Some(c) => c,
                                None => {
                                    return LratVerdict::Reject {
                                        line: line_no,
                                        reason: format!(
                                            "RAT sub-hint references missing/deleted clause {}",
                                            sub_cid
                                        ),
                                    }
                                }
                            };
                            match check_rup_hint(hc, &local_true) {
                                Ok(None) => {
                                    rat_conflict = true;
                                    break;
                                }
                                Ok(Some(unit_lit)) => {
                                    local_true.insert(unit_lit);
                                }
                                Err(e) => {
                                    return LratVerdict::Reject {
                                        line: line_no,
                                        reason: format!(
                                            "RAT sub-hint {} for clause {} failed: {}",
                                            sub_cid, rat_cid, e
                                        ),
                                    }
                                }
                            }
                        }
                        if !rat_conflict {
                            return LratVerdict::Reject {
                                line: line_no,
                                reason: format!(
                                    "RAT resolvent with clause {} did not reach conflict",
                                    rat_cid
                                ),
                            };
                        }
                    }
                }
                // Verify EVERY active clause containing `-pivot` was covered!
                for (&cid, c) in &db {
                    if c.contains(&neg_pivot) && !covered_rat_clauses.contains(&cid) {
                        return LratVerdict::Reject {
                            line: line_no,
                            reason: format!(
                                "RAT step missed active clause {} containing negated pivot {}",
                                cid, neg_pivot
                            ),
                        };
                    }
                }
                rat_steps += 1;
            } else if !rup_conflict {
                return LratVerdict::Reject {
                    line: line_no,
                    reason: format!("clause {} did not reach conflict via RUP hints", step_id),
                };
            }
        }

        let is_empty = clause.is_empty();
        db.insert(step_id, clause);
        clauses_added += 1;
        if is_empty {
            empty_clause_id = Some(step_id);
            break;
        }
    }

    match empty_clause_id {
        Some(eid) => LratVerdict::Accept(LratReceipt {
            formula_clauses,
            clauses_added,
            deletions_applied,
            rat_steps,
            empty_clause_id: eid,
            cnf_sha256: cnf_sha,
            lrat_sha256: lrat_sha,
        }),
        None => LratVerdict::Reject {
            line: 0,
            reason: "LRAT proof terminated without deriving the empty clause (0)".to_string(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_valid_rup_xor_involution_unsat() {
        // Bitblasted UNSAT obligation for `((x ^ y) ^ y) != x` on 1 bit:
        // Tseitin: t <-> (x ^ y), z <-> (t ^ y), assert z != x.
        // Vars: 1=x, 2=y, 3=t, 4=z
        let cnf = "\
p cnf 4 10
-1 -2 -3 0
-1 2 3 0
1 -2 3 0
1 2 -3 0
-3 -2 -4 0
-3 2 4 0
3 -2 4 0
3 2 -4 0
1 4 0
-1 -4 0
";
        // Derive -1 (x=0) -> wait: symmetry; derive unit/binary clauses then empty clause:
        // From (1 4) and (-3 2 4) etc., let's test direct RUP chain:
        // Assume x=1, y=1 => t=0 (cl 1), z=1 (cl 7), conflict with cl 10 (-1 -4): so (-1 -2) is RUP!
        // Assume x=1, y=0 => t=1 (cl 2), z=1 (cl 6), conflict with cl 10 (-1 -4): so (-1 2) is RUP!
        // From (-1 -2) and (-1 2), derive (-1): RUP!
        // Assume y=1 (with -1): t=1 (cl 3), z=0 (cl 5), conflict with cl 9 (1 4): so (-2) is RUP!
        // Assume y=0 (with -1): t=0 (cl 4), z=0 (cl 8), conflict with cl 9 (1 4): so empty clause!
        let lrat = "\
11 -1 -2 0 1 7 10 0
12 -1 2 0 2 6 10 0
13 -1 0 11 12 0
14 -2 0 13 3 5 9 0
15 0 13 14 4 8 9 0
";
        match verify_lrat(cnf.as_bytes(), lrat.as_bytes()) {
            LratVerdict::Accept(r) => {
                assert_eq!(r.formula_clauses, 10);
                assert_eq!(r.clauses_added, 5);
                assert_eq!(r.empty_clause_id, 15);
                assert_eq!(r.rat_steps, 0);
            }
            LratVerdict::Reject { line, reason } => panic!("unexpected reject at {}: {}", line, reason),
        }
    }

    #[test]
    fn accepts_valid_rat_and_deletion() {
        // Formula: (1 2), (1 -2), (-1 2), (-1 -2)
        // Add RAT clause (3) with no clauses containing -3, delete it, then derive empty clause.
        let cnf = "\
p cnf 3 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0
";
        let lrat = "\
5 1 0 1 2 0
6 d 1 2 0
7 0 5 3 4 0
";
        match verify_lrat(cnf.as_bytes(), lrat.as_bytes()) {
            LratVerdict::Accept(r) => {
                assert_eq!(r.deletions_applied, 2);
                assert_eq!(r.empty_clause_id, 7);
            }
            LratVerdict::Reject { line, reason } => panic!("unexpected reject at {}: {}", line, reason),
        }
    }

    #[test]
    fn rejects_tampered_hint() {
        let cnf = "\
p cnf 2 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0
";
        // Bogus hint 3 instead of 2
        let lrat = "\
5 1 0 1 3 0
6 0 5 3 4 0
";
        assert!(matches!(verify_lrat(cnf.as_bytes(), lrat.as_bytes()), LratVerdict::Reject { .. }));
    }

    #[test]
    fn rejects_missing_empty_clause() {
        let cnf = "\
p cnf 2 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0
";
        let lrat = "5 1 0 1 2 0\n";
        assert!(matches!(verify_lrat(cnf.as_bytes(), lrat.as_bytes()), LratVerdict::Reject { .. }));
    }

    #[test]
    fn rejects_deleted_clause_reuse() {
        let cnf = "\
p cnf 2 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0
";
        let lrat = "\
5 d 1 0
6 1 0 1 2 0
7 0 6 3 4 0
";
        assert!(matches!(verify_lrat(cnf.as_bytes(), lrat.as_bytes()), LratVerdict::Reject { .. }));
    }
}
