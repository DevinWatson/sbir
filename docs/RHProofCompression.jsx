import React, { useState, useEffect, useRef, useMemo, useCallback } from 'react';
import {
  Play,
  Pause,
  ChevronLeft,
  ChevronRight,
  Cpu,
  BookOpen,
  ShieldCheck,
  Layers,
  GitBranch,
  Zap,
  AlertTriangle,
  CheckCircle2,
  Lock,
  Sparkles,
  Activity,
  Eye,
} from 'lucide-react';

// ============================================================================
// VERIFIED DATA BUNDLE (Strictly from README.md & CLAUDE_ARTIFACT_RH_DECOMPOSITION_PLAN.md)
// ============================================================================
const DATA = {
  acts: [
    { id: 0, num: 'I', short: 'Analytic Surface', title: 'The Analytic Target & Formal Statement Boundary' },
    { id: 1, num: 'II', short: 'de Bruijn Factor', title: 'Elaboration & Wiedijk’s de Bruijn Factor' },
    { id: 2, num: 'III', short: 'Golf vs Structure', title: 'Formatting Golf vs. Structural Complexity Reduction' },
    { id: 3, num: 'IV', short: 'Kernel Spine', title: 'Kernel-Level lean4export Proof-Spine Compression' },
    { id: 4, num: 'V', short: 'Surface Pareto', title: 'Surface .lean Compression: Pareto Tail & Rewriting' },
    { id: 5, num: 'VI', short: 'Early Cutoff', title: 'Prop Proof Irrelevance, Early Cutoff & Blast Radius' },
    { id: 6, num: 'VII', short: 'Trust Boundary', title: 'Trust Boundaries: Track A (SBIR v1) vs. Track B (RH)' },
  ],
  headlines: [
    { name: 'riemannHypothesis', kind: 'ζ(s)', note: 'Nontrivial zeros of ζ(s) lie on Re(s) = 1/2' },
    { name: 'riemannZeta_eq_zero_re', kind: 'ζ(s)', note: 'Critical strip zero real-part characterization' },
    { name: 'LFunction_ne_zero_of_half_lt_re', kind: 'L(s,χ)', note: 'Zero-free right half-plane Re(s) > 1/2' },
    { name: 'LFunction_eq_zero_re', kind: 'L(s,χ)', note: 'Dirichlet L-function critical-line zero locus' },
    { name: 'LFunction_eq_zero_re_of_isPrimitive', kind: 'L(s,χ)', note: 'Primitive character L-function zero locus' },
  ],
  axioms: ['propext', 'Classical.choice', 'Quot.sound'],
  trackBScale: {
    workspace: { files: 59248, totalLines: 14329427, codeLines: 12474203 },
    grhCompact: { files: 796, totalLines: 112854, codeLines: 76166, bytes: 7533866, thms: 6193, thmLines: 58826 },
    ndjson: {
      decls: 1484733,
      thms: 1246110,
      defs: 214241,
      levels: 21604,
      exprs: 1065214335,
      rawGib: 61.57,
      zstGib: 7.70,
    },
  },
  spinePasses: [
    {
      id: 0,
      label: 'Raw Export',
      tag: 'Baseline',
      decls: 1484733,
      foldRecords: 1484733,
      thms: 1246110,
      defs: 214241,
      exprs: 1065214335,
      rawGib: 61.57,
      zstGib: 7.70,
      levels: 21604,
      mathNote: 'Raw elaborated CIC terms from community-rh / GRH.',
      sysNote: '1.065B lean4export v3.1 NDJSON nodes; 61.57 GiB raw / 7.70 GiB .zst.',
    },
    {
      id: 1,
      label: 'Pass 1: Reachability',
      tag: 'pass1_dead_decls = 0',
      decls: 1484733,
      foldRecords: 1484733,
      thms: 1246110,
      defs: 214241,
      exprs: 1065214335,
      rawGib: 61.57,
      zstGib: 7.70,
      levels: 21604,
      mathNote: 'Upstream RH export was already root-cone pruned (0 dead decls).',
      sysNote: 'pass1_dead_decls = 0 on RH; local slice pruned 38,521 dead decls.',
    },
    {
      id: 2,
      label: 'Pass 2: α-Dedup',
      tag: '287,753 thms + 11,184 defs',
      decls: 1185796,
      foldRecords: 1169513,
      thms: 958357,
      defs: 196325,
      exprs: 1031200000,
      rawGib: 57.8,
      zstGib: 7.21,
      levels: 22100,
      mathNote: 'Quotients α-identical proofs & non-pinned Defs modulo de Bruijn indices.',
      sysNote: 'compact_big.rs hash-consing (hyp-permutation quotient is in small passes.rs only).',
    },
    {
      id: 3,
      label: 'Pass 3: Normalization',
      tag: '5,403,709 rewrites',
      decls: 1185796,
      foldRecords: 1169513,
      thms: 958357,
      defs: 196325,
      exprs: 1012400000,
      rawGib: 55.6,
      zstGib: 6.95,
      levels: 22450,
      mathNote: 'Contracts mdata, β/ζ redexes, id, Eq.symm/trans/refl via Prop irrelevance.',
      sysNote: '5,403,709 algebraic proof-term rewrites in v2.',
    },
    {
      id: 4,
      label: 'Pass 4–5: Inline & Emit (v2)',
      tag: 'con-ron exit=0',
      decls: 611185,
      foldRecords: 594902,
      thms: 390526,
      defs: 196325,
      exprs: 997195263,
      rawGib: 53.4,
      zstGib: 6.68,
      levels: 22740,
      mathNote: 'Inlines single-use proof terms into callers; preserves every theorem statement.',
      sysNote: 'con-ron: 997,195,263 exprs (−6.4%), 53.4 GiB (−13.3%), 594,902 fold records (Δ=16,283).',
    },
  ],
  dupClusters: [
    { name: 'norm_log_sub_logTaylor_le._simp_1_1', before: 5102, after: 1 },
    { name: 'WeilDeligne.exists_pow_eq_pow_of_deg_eq._simp_1_1', before: 4489, after: 1 },
    { name: 'exists_is_basis_integral._simp_1_2', before: 3426, after: 1 },
  ],
  topParetoTheorems: [
    { name: 'ribet_first_order', lines: 155, rank: 1 },
    { name: 'exists_isLaw', lines: 148, rank: 2 },
    { name: 'exists_rep_of_cuspidal_type', lines: 142, rank: 3 },
    { name: 'Top 500 theorems (8.07%)', lines: 24784, rank: 500, pct: 42.13 },
  ],
  atomBytes: [
    { idx: '00–03', field: 'MAGIC / VER', hex: '53 42 49 52', desc: 'SBIR v1 16-byte aligned section header (0x53424952), no float types.' },
    { idx: '04–07', field: 'RULE / OP', hex: '0E 01 00 04', desc: 'Rule tag (E_EVAL / C_EVAL / T_LIT / W_NAT_OP) + DEP_FLAG_BUILTIN.' },
    { idx: '08–11', field: 'MANT / LIMB', hex: '2A 00 00 00', desc: 'Little-endian BigNat limb or DyadicBall (m, mExp, err, errExp) payload.' },
    { idx: '12–15', field: 'MERKLE / AUX', hex: '9F C3 7A 11', desc: 'SHA-256 Leaf-0 / Merkle commitment; .sbview metadata stripped outside root.' },
  ],
  priorArt: [
    { title: 'de Bruijn Criterion', ref: 'N. G. de Bruijn', desc: 'Untrusted compressor + small independent trusted checker.' },
    { title: 'de Bruijn Factor', ref: 'F. Wiedijk', desc: 'Tactics act as decompressors from surface Lean to explicit CIC terms.' },
    { title: 'Proof-Term Compression', ref: 'Berghofer & Nipkow (TPHOLs 2000)', desc: 'Inlining, normalization, and shared DAG emission for proof terms.' },
    { title: 'Hash-Consing & α-Dedup', ref: 'LEAN-GitHub (arXiv:2407.17227)', desc: 'De Bruijn index canonicalization & proof-irrelevance deduplication.' },
    { title: 'Minimal-DAG Compression', ref: 'arXiv:2602.15511', desc: 'Structural sharing and DAG minimization in formal proof exports.' },
    { title: 'Module System', ref: 'Lean 4 Built-in Module System', desc: 'Proof-body privacy for incremental builds, complemented by .sbih CAS.' },
  ],
};

// ============================================================================
// ANIMATED NUMBER HOOK
// ============================================================================
function useAnimatedNumber(target, duration = 450) {
  const [val, setVal] = useState(target);
  const prevRef = useRef(target);

  useEffect(() => {
    const start = prevRef.current;
    const diff = target - start;
    if (Math.abs(diff) < 1e-6) {
      setVal(target);
      return;
    }
    let rafId = null;
    const t0 = performance.now();
    const step = (now) => {
      const p = Math.min(1, (now - t0) / duration);
      const eased = 1 - Math.pow(1 - p, 3);
      setVal(start + diff * eased);
      if (p < 1) {
        rafId = requestAnimationFrame(step);
      } else {
        prevRef.current = target;
        setVal(target);
      }
    };
    rafId = requestAnimationFrame(step);
    return () => {
      if (rafId) cancelAnimationFrame(rafId);
      prevRef.current = target;
    };
  }, [target, duration]);

  return val;
}

const fmtInt = (n) => Math.round(n).toLocaleString('en-US');

// ============================================================================
// ACT I: ANALYTIC SURFACE & FORMAL STATEMENT BOUNDARY
// ============================================================================
function Act1Analytic({ lens }) {
  const [phase, setPhase] = useState(0);
  const [selectedThm, setSelectedThm] = useState(0);

  useEffect(() => {
    const timer = setInterval(() => setPhase((p) => (p + 1) % 360), 40);
    return () => clearInterval(timer);
  }, []);

  const zeros = [14.13, 21.02, 25.01, 30.42, 32.94, 37.59];
  const pulse = 0.5 + 0.5 * Math.sin((phase * Math.PI) / 45);

  return (
    <div className="grid grid-cols-1 lg:grid-cols-12 gap-5">
      <div className="lg:col-span-7 rounded-xl border border-slate-800 bg-[#0B1120] p-4 relative overflow-hidden">
        <div className="flex items-center justify-between mb-3">
          <span className="text-xs font-mono uppercase tracking-wider text-violet-300 flex items-center gap-1.5">
            <Sparkles className="w-3.5 h-3.5" /> Critical Strip 0 &lt; Re(s) &lt; 1
          </span>
          <span className="text-[11px] font-mono text-slate-400">
            Symmetry s ↔ 1 − s · Critical Line Re(s) = 1/2
          </span>
        </div>

        <svg viewBox="0 0 560 320" className="w-full h-64 rounded-lg bg-[#070B14] border border-slate-800/80">
          <defs>
            <linearGradient id="stripGrad" x1="0" x2="1" y1="0" y2="0">
              <stop offset="0%" stopColor="#A78BFA" stopOpacity="0.03" />
              <stop offset="50%" stopColor="#A78BFA" stopOpacity="0.16" />
              <stop offset="100%" stopColor="#A78BFA" stopOpacity="0.03" />
            </linearGradient>
            <radialGradient id="zeroGlow">
              <stop offset="0%" stopColor="#22D3EE" stopOpacity="0.95" />
              <stop offset="100%" stopColor="#22D3EE" stopOpacity="0" />
            </radialGradient>
          </defs>

          {/* Hairline grid */}
          {[80, 140, 200, 260, 320, 380, 440].map((x) => (
            <line key={x} x1={x} y1="20" x2={x} y2="300" stroke="#141D2E" strokeWidth="1" />
          ))}
          {[60, 110, 160, 210, 260].map((y) => (
            <line key={y} x1="40" y1={y} x2="520" y2={y} stroke="#141D2E" strokeWidth="1" />
          ))}

          {/* Critical strip 0 < Re(s) < 1 */}
          <rect x="160" y="25" width="240" height="270" fill="url(#stripGrad)" />
          <line x1="160" y1="25" x2="160" y2="295" stroke="#475569" strokeDasharray="4 4" />
          <line x1="400" y1="25" x2="400" y2="295" stroke="#475569" strokeDasharray="4 4" />

          {/* Critical line Re(s) = 1/2 */}
          <line
            x1="280"
            y1="20"
            x2="280"
            y2="300"
            stroke="#A78BFA"
            strokeWidth={2 + pulse * 1.2}
            strokeOpacity={0.75 + pulse * 0.25}
          />

          {/* Real axis */}
          <line x1="40" y1="270" x2="520" y2="270" stroke="#334155" strokeWidth="1.2" />

          {/* Functional equation reflection arc s <-> 1-s */}
          <path
            d="M 215 110 Q 280 72 345 110"
            fill="none"
            stroke="#F59E0B"
            strokeWidth="1.5"
            strokeDasharray="5 4"
            strokeDashoffset={-phase * 0.6}
          />
          <circle cx="215" cy="110" r="3.5" fill="#F59E0B" />
          <circle cx="345" cy="110" r="3.5" fill="#F59E0B" />
          <text x="192" y="102" fill="#FBBF24" fontSize="10" fontFamily="monospace">1 − s</text>
          <text x="352" y="102" fill="#FBBF24" fontSize="10" fontFamily="monospace">s</text>

          {/* Zeros on critical line */}
          {zeros.map((z, i) => {
            const y = 245 - i * 36;
            const r = 4.2 + 1.8 * Math.sin((phase * Math.PI) / 30 + i);
            return (
              <g key={z}>
                <circle cx="280" cy={y} r={r * 2.5} fill="url(#zeroGlow)" opacity={0.45} />
                <circle cx="280" cy={y} r={r} fill="#22D3EE" stroke="#E0F2FE" strokeWidth="1" />
                <text x="292" y={y + 3} fill="#94A3B8" fontSize="10" fontFamily="monospace">
                  ρ{i + 1} ≈ 1/2 + {z}i
                </text>
              </g>
            );
          })}

          {/* Labels */}
          <text x="148" y="286" fill="#94A3B8" fontSize="10" fontFamily="monospace">Re=0</text>
          <text x="258" y="286" fill="#C4B5FD" fontSize="10" fontFamily="monospace">Re=1/2</text>
          <text x="388" y="286" fill="#94A3B8" fontSize="10" fontFamily="monospace">Re=1</text>
          <text x="415" y="55" fill="#A78BFA" fontSize="11" fontFamily="monospace">ζ(s), L(s, χ)</text>
        </svg>

        <p className="mt-3 text-xs text-slate-300 leading-relaxed">
          {lens === 'math'
            ? 'Analytic statement target: every nontrivial zero ρ of ζ(s) and primitive Dirichlet L(s, χ) inside 0 < Re(s) < 1 satisfies Re(ρ) = 1/2. This project proves no new mathematics; it compresses and audits the upstream formalization.'
            : 'Statement boundary: upstream community-rh / grh-compact elaborates these 5 analytic theorems into a 1.065B-node CIC DAG. Compression passes must preserve their exact kernel types and axiom footprint.'}
        </p>
      </div>

      <div className="lg:col-span-5 flex flex-col gap-4">
        <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-4">
          <div className="text-xs font-mono uppercase tracking-wider text-cyan-300 mb-2.5 flex items-center gap-1.5">
            <GitBranch className="w-3.5 h-3.5" /> 5 Headline RH / GRH Theorems (con-ron Verified)
          </div>
          <div className="space-y-2">
            {DATA.headlines.map((thm, idx) => (
              <button
                key={thm.name}
                onClick={() => setSelectedThm(idx)}
                className={`w-full text-left px-3 py-2 rounded-lg border transition-colors ${
                  selectedThm === idx
                    ? 'border-cyan-400/70 bg-cyan-950/30 text-cyan-100'
                    : 'border-slate-800 bg-[#070B14] text-slate-300 hover:border-slate-700'
                }`}
              >
                <div className="flex items-center justify-between gap-2">
                  <span className="font-mono text-xs truncate">{thm.name}</span>
                  <span className="text-[10px] font-mono px-1.5 py-0.5 rounded bg-violet-950/70 text-violet-300 border border-violet-700/40 shrink-0">
                    {thm.kind}
                  </span>
                </div>
                {selectedThm === idx && (
                  <div className="text-[11px] text-slate-400 mt-1">{thm.note}</div>
                )}
              </button>
            ))}
          </div>
        </div>

        <div className="rounded-xl border border-amber-500/40 bg-amber-950/15 p-4">
          <div className="flex items-center justify-between mb-2">
            <span className="text-xs font-mono uppercase tracking-wider text-amber-300 flex items-center gap-1.5">
              <Lock className="w-3.5 h-3.5" /> Axiom Bar (Locked)
            </span>
            <span className="text-[11px] font-mono text-emerald-300 bg-emerald-950/50 border border-emerald-700/40 px-2 py-0.5 rounded">
              0 sorry
            </span>
          </div>
          <div className="flex flex-wrap gap-2">
            {DATA.axioms.map((ax) => (
              <span
                key={ax}
                className="font-mono text-xs px-2.5 py-1 rounded bg-[#070B14] border border-amber-500/40 text-amber-200"
              >
                {ax}
              </span>
            ))}
          </div>
          <p className="text-[11px] text-slate-400 mt-2.5">
            Protected by stock <code className="text-amber-300">con-ron --verified --compare</code> against the independent challenge file.
          </p>
        </div>
      </div>
    </div>
  );
}

// ============================================================================
// ACT II: ELABORATION & WIEDIJK'S DE BRUIJN FACTOR
// ============================================================================
function Act2DeBruijn({ lens }) {
  const [layer, setLayer] = useState(2);

  const layers = [
    {
      title: '1. Full community-rh Workspace (w/ Vendored Mathlib)',
      badge: 'Includes Mathlib + Batteries + Aesop',
      color: 'violet',
      stats: [
        { k: 'Files', v: '59,248' },
        { k: 'Total Lines', v: '14,329,427' },
        { k: 'Code Lines', v: '12,474,203' },
      ],
      desc: 'Entire workspace footprint when vendored dependencies are included. Must never be conflated with RH-only source size.',
    },
    {
      title: '2. grh-compact RH-Only Repository',
      badge: 'RH-Specific Lean 4 Source',
      color: 'emerald',
      stats: [
        { k: 'Files', v: '796' },
        { k: 'Total Lines', v: '112,854' },
        { k: 'Code Lines', v: '76,166' },
        { k: 'Theorems', v: '6,193' },
      ],
      desc: 'Human-authored RH/GRH Lean 4 tactics (simp, ring, linarith, typeclass synthesis) before elaboration.',
    },
    {
      id: 2,
      title: '3. Exported lean4export v3.1 Kernel NDJSON',
      badge: 'Track B Kernel Artifact',
      color: 'cyan',
      stats: [
        { k: 'Declarations', v: '1,484,733' },
        { k: 'Theorems / Defs', v: '1,246,110 / 214,241' },
        { k: 'Expr Nodes', v: '1,065,214,335 (1.065B)' },
        { k: 'Size (Raw / .zst)', v: '61.57 GiB / 7.70 GiB' },
      ],
      desc: 'Explicit CIC proof terms (Sort, Const, App, Lam, ForallE, LetE, Proj, BVar). Tactics expand ~76k code lines into 1.065B kernel expressions.',
    },
  ];

  const ratio = (1065214335 / 76166).toFixed(0);

  return (
    <div className="space-y-5">
      <div className="grid grid-cols-1 lg:grid-cols-3 gap-3">
        {layers.map((l, idx) => {
          const active = layer === idx;
          const borderCls =
            l.color === 'violet'
              ? active ? 'border-violet-400 bg-violet-950/25' : 'border-slate-800 bg-[#0B1120]'
              : l.color === 'emerald'
              ? active ? 'border-emerald-400 bg-emerald-950/25' : 'border-slate-800 bg-[#0B1120]'
              : active ? 'border-cyan-400 bg-cyan-950/25' : 'border-slate-800 bg-[#0B1120]';

          return (
            <button
              key={l.title}
              onClick={() => setLayer(idx)}
              className={`text-left rounded-xl border p-4 transition-all ${borderCls}`}
            >
              <div className="text-[11px] font-mono uppercase tracking-wider text-slate-400 mb-1">
                {l.badge}
              </div>
              <div className="text-sm font-semibold text-slate-100 mb-3">{l.title}</div>
              <div className="grid grid-cols-2 gap-2">
                {l.stats.map((s) => (
                  <div key={s.k} className="rounded bg-[#070B14] px-2.5 py-1.5 border border-slate-800/80">
                    <div className="text-[10px] text-slate-400">{s.k}</div>
                    <div className="font-mono text-xs text-slate-100 font-semibold">{s.v}</div>
                  </div>
                ))}
              </div>
              <p className="mt-3 text-xs text-slate-300 leading-relaxed">{l.desc}</p>
            </button>
          );
        })}
      </div>

      {/* Wiedijk de Bruijn Factor Expansion SVG */}
      <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-4">
        <div className="flex flex-wrap items-center justify-between gap-2 mb-3">
          <div className="text-xs font-mono uppercase tracking-wider text-cyan-300 flex items-center gap-1.5">
            <Layers className="w-3.5 h-3.5" /> Wiedijk’s de Bruijn Factor — “Tactics Are Decompressors”
          </div>
          <span className="text-xs font-mono px-2 py-0.5 rounded bg-cyan-950/50 border border-cyan-700/40 text-cyan-200">
            ~{Number(ratio).toLocaleString()} Expr nodes / RH code line
          </span>
        </div>

        <svg viewBox="0 0 760 130" className="w-full h-32 rounded-lg bg-[#070B14] border border-slate-800/80">
          <rect x="20" y="28" width="165" height="74" rx="8" fill="#064E3B" fillOpacity="0.35" stroke="#34D399" />
          <text x="34" y="54" fill="#A7F3D0" fontSize="11" fontFamily="monospace">Surface .lean</text>
          <text x="34" y="72" fill="#E2E8F0" fontSize="12" fontFamily="monospace">simp; ring; linarith</text>
          <text x="34" y="90" fill="#6EE7B7" fontSize="10" fontFamily="monospace">76,166 code lines</text>

          {/* Expansion fan */}
          <path d="M 185 65 L 330 22 L 330 108 Z" fill="#22D3EE" fillOpacity="0.12" stroke="#22D3EE" strokeDasharray="4 3" />
          <text x="218" y="68" fill="#67E8F9" fontSize="10" fontFamily="monospace">Elaborator</text>

          {/* CIC Term Box */}
          <rect x="330" y="18" width="410" height="94" rx="8" fill="#083344" fillOpacity="0.4" stroke="#22D3EE" />
          <text x="348" y="42" fill="#A5F3FC" fontSize="11" fontFamily="monospace">
            lean4export v3.1 CIC DAG (1,065,214,335 Expr nodes)
          </text>
          {['Sort', 'Const', 'App', 'Lam', 'ForallE', 'LetE', 'Proj', 'BVar'].map((node, i) => (
            <g key={node} transform={`translate(${348 + (i % 4) * 94}, ${54 + Math.floor(i / 4) * 26})`}>
              <rect width="84" height="20" rx="4" fill="#070B14" stroke="#155E75" />
              <text x="42" y="14" textAnchor="middle" fill="#67E8F9" fontSize="10" fontFamily="monospace">
                {node}
              </text>
            </g>
          ))}
        </svg>

        <div className="mt-3 flex items-start gap-2 text-xs text-amber-200/90 bg-amber-950/20 border border-amber-700/30 rounded-lg px-3 py-2">
          <AlertTriangle className="w-4 h-4 text-amber-400 shrink-0 mt-0.5" />
          <span>
            <strong>Track Separation Note:</strong> Track B uses <code className="text-cyan-300">lean4export</code> v3.1 NDJSON checked by stock <code className="text-cyan-300">con-ron</code>. The 16-byte <code className="text-amber-300">SBIR v1</code> binary atom format (Act VII) is Track A’s separate prototype evaluated on 14 small certs — it is <em>not</em> the wire format of the RH export.
            {lens === 'math'
              ? ' Mathematically, every tactic proof expands into an explicit λ-term witness.'
              : ' Systems-wise, this 14,000× expansion drives the 61.57 GiB NDJSON memory/I/O bottleneck.'}
          </span>
        </div>
      </div>
    </div>
  );
}

// ============================================================================
// ACT III: FORMATTING GOLF VS STRUCTURAL COMPLEXITY REDUCTION
// ============================================================================
function Act3GolfVsStructure({ lens }) {
  const [packLevel, setPackLevel] = useState(1);

  return (
    <div className="space-y-4">
      <div className="grid grid-cols-1 lg:grid-cols-2 gap-5">
        {/* Left: Formatting Golf */}
        <div className="rounded-xl border border-rose-500/40 bg-[#0B1120] p-4 flex flex-col justify-between">
          <div>
            <div className="flex items-center justify-between mb-3">
              <span className="text-xs font-mono uppercase tracking-wider text-rose-300 flex items-center gap-1.5">
                <AlertTriangle className="w-3.5 h-3.5" /> Left: Formatting Golf (Illusion)
              </span>
              <span className="text-[11px] font-mono px-2 py-0.5 rounded bg-rose-950/60 border border-rose-700/40 text-rose-200">
                Kernel DAG: 0% change
              </span>
            </div>

            <div className="mb-3">
              <label className="text-xs text-slate-300 flex justify-between mb-1">
                <span>Semicolon Packing (;):</span>
                <span className="font-mono text-rose-300">{packLevel === 0 ? '4 lines' : '1 line (golfed)'}</span>
              </label>
              <input
                type="range"
                min={0}
                max={1}
                step={1}
                value={packLevel}
                onChange={(e) => setPackLevel(Number(e.target.value))}
                className="w-full accent-rose-400"
              />
            </div>

            <pre className="rounded-lg bg-[#070B14] border border-slate-800 p-3 font-mono text-xs text-slate-200 overflow-x-auto">
{packLevel === 0
  ? `theorem demo (x : ℝ) : ... := by
  intro hx
  simp [h1, h2]
  ring
  linarith`
  : `theorem demo (x : ℝ) : ... := by intro hx; simp [h1, h2]; ring; linarith`}
            </pre>
          </div>

          <div className="mt-4 rounded-lg bg-rose-950/20 border border-rose-800/40 p-3 text-xs text-slate-300 space-y-1">
            <div className="font-mono text-rose-300">Elaborated Kernel Exprs: 1,065,214,335 (unchanged)</div>
            <p className="text-[11px] text-slate-400">
              Packing tactics with <code>;</code> shrinks surface line count visually without altering the elaborated CIC DAG. Note: no raw uncompressed <code>con-ron</code> check-time baseline was measured on the full RH export.
            </p>
          </div>
        </div>

        {/* Right: Structural & Mathematical Reduction */}
        <div className="rounded-xl border border-emerald-500/40 bg-[#0B1120] p-4">
          <div className="flex items-center justify-between mb-3">
            <span className="text-xs font-mono uppercase tracking-wider text-emerald-300 flex items-center gap-1.5">
              <CheckCircle2 className="w-3.5 h-3.5" /> Right: Structural &amp; Mathematical Reduction
            </span>
            <span className="text-[11px] font-mono px-2 py-0.5 rounded bg-emerald-950/60 border border-emerald-700/40 text-emerald-200">
              Genuine DAG / LoC Cut
            </span>
          </div>

          <div className="space-y-2.5">
            {[
              {
                axis: '1. α-Deduplication (Kernel)',
                effect: '287,753 thms + 11,184 defs merged',
                detail: lens === 'math'
                  ? 'Collapses α-equivalent proof terms modulo de Bruijn indices.'
                  : 'Hash-consing in compact_big.rs shrinks duplicate subgraphs.',
              },
              {
                axis: '2. β/ζ & Equational Normalization',
                effect: '5,403,709 proof-term rewrites',
                detail: lens === 'math'
                  ? 'Contracts Eq.symm/trans/refl & mdata justified by Prop proof irrelevance.'
                  : 'Reduces redexes before single-use inlining and NDJSON emission.',
              },
              {
                axis: '3. Chapter & Import Consolidation',
                effect: '14 → 5 chapters, 3.12× faster Lean build',
                detail: lens === 'math'
                  ? 'Removes redundant module boundaries and 107 unused imports.'
                  : 'Cuts 73.6s → 23.6s compile time and 63.4 → 26.8 KB on live stock Lean.',
              },
              {
                axis: '4. Layer-5 Mathematical Rewriting',
                effect: '−34.3% lines (3,185 → 2,093) on 10/10 modules',
                detail: lens === 'math'
                  ? 'Replaces verbose multi-step derivations with cleaner mathematical arguments.'
                  : 'Stock Lean exit=0 + standard axioms (see Act V for adversarial caveats).',
              },
            ].map((item) => (
              <div key={item.axis} className="rounded-lg bg-[#070B14] border border-slate-800 p-2.5">
                <div className="flex items-center justify-between gap-2">
                  <span className="text-xs font-semibold text-emerald-200">{item.axis}</span>
                  <span className="text-[11px] font-mono text-cyan-300">{item.effect}</span>
                </div>
                <p className="text-[11px] text-slate-400 mt-1">{item.detail}</p>
              </div>
            ))}
          </div>
        </div>
      </div>
    </div>
  );
}

// ============================================================================
// ACT IV: KERNEL-LEVEL LEAN4EXPORT PROOF-SPINE COMPRESSION (CANVAS)
// ============================================================================
function Act4KernelSpine({ lens }) {
  const [passIdx, setPassIdx] = useState(4);
  const [sliceMode, setSliceMode] = useState('rh'); // 'rh' | 'v21'
  const canvasRef = useRef(null);

  const cur = DATA.spinePasses[passIdx];
  const animExprs = useAnimatedNumber(cur.exprs / 1e9, 450);
  const animThms = useAnimatedNumber(cur.thms, 450);
  const animGib = useAnimatedNumber(cur.rawGib, 450);

  // 60fps DPR-scaled HTML5 Canvas DAG visualization
  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    const ctx = canvas.getContext('2d');
    let rafId = null;
    let t = 0;

    // Generate deterministic nodes representing proof spine
    const nodes = Array.from({ length: 34 }, (_, i) => {
      const layer = Math.floor(i / 7);
      const col = i % 7;
      return {
        id: i,
        bx: 52 + col * 86 + (layer % 2) * 24,
        by: 34 + layer * 44,
        isDup: i % 5 === 2 || i % 6 === 4,
        isSingleUse: i % 3 === 1,
        isRoot: layer === 0 && (col === 2 || col === 4),
      };
    });

    const render = () => {
      t += 0.03;
      const dpr = window.devicePixelRatio || 1;
      const rect = canvas.getBoundingClientRect();
      const w = Math.max(320, rect.width);
      const h = 230;
      if (canvas.width !== Math.floor(w * dpr) || canvas.height !== Math.floor(h * dpr)) {
        canvas.width = Math.floor(w * dpr);
        canvas.height = Math.floor(h * dpr);
      }
      ctx.save();
      ctx.scale(dpr, dpr);
      ctx.clearRect(0, 0, w, h);

      // Background subtle grid
      ctx.strokeStyle = '#141D2E';
      ctx.lineWidth = 1;
      for (let gx = 0; gx < w; gx += 40) {
        ctx.beginPath();
        ctx.moveTo(gx, 0);
        ctx.lineTo(gx, h);
        ctx.stroke();
      }

      const scaleX = w / 640;

      // Edges
      nodes.forEach((n, idx) => {
        if (idx + 7 < nodes.length) {
          const target = nodes[idx + 7];
          const hidden = passIdx >= 4 && n.isSingleUse;
          ctx.beginPath();
          ctx.moveTo(n.bx * scaleX, n.by);
          ctx.lineTo(target.bx * scaleX, target.by);
          ctx.strokeStyle = hidden
            ? 'rgba(52, 211, 153, 0.12)'
            : passIdx === 3
            ? 'rgba(251, 191, 36, 0.35)'
            : 'rgba(34, 211, 238, 0.25)';
          ctx.lineWidth = 1.2;
          ctx.stroke();
        }
      });

      // Nodes
      nodes.forEach((n, idx) => {
        let x = n.bx * scaleX;
        let y = n.by + Math.sin(t + idx * 0.4) * 1.8;

        // Pass 2: alpha-dup nodes snap toward canonical cluster
        if (passIdx >= 2 && n.isDup) {
          x = (240 + (idx % 3) * 10) * scaleX;
          y = 110 + Math.cos(t + idx) * 1.5;
        }
        // Pass 4: single-use nodes inline & fade
        const inlined = passIdx >= 4 && n.isSingleUse;

        ctx.beginPath();
        ctx.arc(x, y, n.isRoot ? 6.5 : inlined ? 2.5 : 4.5, 0, Math.PI * 2);
        if (n.isRoot) {
          ctx.fillStyle = '#F59E0B';
        } else if (inlined) {
          ctx.fillStyle = 'rgba(52, 211, 153, 0.35)';
        } else if (passIdx >= 2 && n.isDup) {
          ctx.fillStyle = '#34D399';
        } else if (passIdx === 3) {
          ctx.fillStyle = '#FBBF24';
        } else {
          ctx.fillStyle = '#22D3EE';
        }
        ctx.fill();
      });

      ctx.restore();
      rafId = requestAnimationFrame(render);
    };

    rafId = requestAnimationFrame(render);
    return () => {
      if (rafId) cancelAnimationFrame(rafId);
    };
  }, [passIdx]);

  return (
    <div className="space-y-4">
      {/* Mode toggle + Pass Scrubber */}
      <div className="flex flex-wrap items-center justify-between gap-3">
        <div className="flex flex-wrap gap-1.5">
          {DATA.spinePasses.map((p, idx) => (
            <button
              key={p.id}
              onClick={() => setPassIdx(idx)}
              className={`px-3 py-1.5 rounded-lg text-xs font-mono border transition-colors ${
                passIdx === idx
                  ? 'bg-cyan-950/60 border-cyan-400 text-cyan-100'
                  : 'bg-[#0B1120] border-slate-800 text-slate-400 hover:text-slate-200'
              }`}
            >
              {p.label}
            </button>
          ))}
        </div>
        <div className="flex rounded-lg border border-slate-800 bg-[#0B1120] p-0.5 text-xs font-mono">
          <button
            onClick={() => setSliceMode('rh')}
            className={`px-2.5 py-1 rounded ${sliceMode === 'rh' ? 'bg-cyan-950 text-cyan-200' : 'text-slate-400'}`}
          >
            Full RH (1.065B)
          </button>
          <button
            onClick={() => setSliceMode('v21')}
            className={`px-2.5 py-1 rounded ${sliceMode === 'v21' ? 'bg-emerald-950 text-emerald-200' : 'text-slate-400'}`}
          >
            v2.1 Local Slice (53.7k)
          </button>
        </div>
      </div>

      {sliceMode === 'rh' ? (
        <div className="grid grid-cols-1 lg:grid-cols-12 gap-4">
          <div className="lg:col-span-7 rounded-xl border border-slate-800 bg-[#0B1120] p-4">
            <div className="flex items-center justify-between mb-2">
              <span className="text-xs font-mono text-cyan-300">{cur.label} — {cur.tag}</span>
              <span className="text-[11px] font-mono text-slate-400">60fps Proof-DAG Scrub</span>
            </div>
            <canvas ref={canvasRef} className="w-full h-[230px] rounded-lg bg-[#070B14] border border-slate-800/80" />
            <p className="mt-2.5 text-xs text-slate-300">
              {lens === 'math' ? cur.mathNote : cur.sysNote}
            </p>
          </div>

          <div className="lg:col-span-5 space-y-3">
            <div className="grid grid-cols-3 gap-2">
              <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-3">
                <div className="text-[10px] font-mono text-slate-400">con-ron Exprs</div>
                <div className="font-mono text-base font-bold text-cyan-300">{animExprs.toFixed(3)}B</div>
                <div className="text-[10px] text-emerald-300">−6.4% at v2</div>
              </div>
              <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-3">
                <div className="text-[10px] font-mono text-slate-400">Theorems</div>
                <div className="font-mono text-base font-bold text-emerald-300">{fmtInt(animThms)}</div>
                <div className="text-[10px] text-slate-400">v1: 311,022 (−75.04%)</div>
              </div>
              <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-3">
                <div className="text-[10px] font-mono text-slate-400">Raw NDJSON</div>
                <div className="font-mono text-base font-bold text-amber-300">{animGib.toFixed(2)} GiB</div>
                <div className="text-[10px] text-slate-400">.zst: {cur.zstGib.toFixed(2)} GiB</div>
              </div>
            </div>

            <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-3">
              <div className="text-[11px] font-mono uppercase text-emerald-300 mb-2">
                Top α-Duplicate Clusters (rh_spine_plan.json)
              </div>
              <div className="space-y-1.5">
                {DATA.dupClusters.map((c) => (
                  <div key={c.name} className="flex items-center justify-between text-[11px] font-mono bg-[#070B14] px-2.5 py-1.5 rounded border border-slate-800/80">
                    <span className="truncate text-slate-300 mr-2">{c.name}</span>
                    <span className="text-emerald-300 shrink-0">{c.before.toLocaleString()} → {c.after}</span>
                  </div>
                ))}
              </div>
            </div>

            <div className="rounded-xl border border-amber-700/40 bg-amber-950/15 p-3 text-[11px] text-slate-300 space-y-1">
              <div>
                <strong className="text-amber-300">Counting Transparency:</strong> <code>con-ron</code> counts <code>524,975</code> (v1) / <code>594,902</code> (v2) fold records vs. <code>541,258</code> / <code>611,185</code> emitted decls — exact <strong>16,283</strong> delta (types + ctors + recs − ind_groups). Levels: <code>21,604 → 22,579</code> (v1) / <code>22,740</code> (v2, +5%).
              </div>
              <div className="text-slate-400">
                <strong>Timing Caveat:</strong> <code>con-ron</code> check times (<code>918.0s</code> v1, <code>318.3s</code> v2, both <code>exit=0</code>) are single runs on different EC2 hosts with no raw baseline.
              </div>
            </div>
          </div>
        </div>
      ) : (
        <div className="rounded-xl border border-emerald-500/40 bg-[#0B1120] p-5">
          <div className="flex items-center justify-between mb-3">
            <span className="text-sm font-semibold text-emerald-200 font-mono">
              v2.1 Local Benchmark — challenge_simplified.ndjson
            </span>
            <span className="text-xs font-mono px-2.5 py-1 rounded bg-emerald-950/60 border border-emerald-600/40 text-emerald-300">
              3.50 s · stock con-ron exit=0 · sbir-spine 17/17 tests
            </span>
          </div>
          <div className="grid grid-cols-1 sm:grid-cols-3 gap-4">
            {[
              { label: 'Declarations', before: '53,718', after: '10,790', cut: '−79.9%' },
              { label: 'Theorems', before: '40,430', after: '5,244', cut: '−87.0%' },
              { label: 'Expressions', before: '6,112,233', after: '990,084', cut: '−83.8%' },
            ].map((m) => (
              <div key={m.label} className="rounded-lg bg-[#070B14] border border-slate-800 p-3">
                <div className="text-xs text-slate-400">{m.label}</div>
                <div className="font-mono text-sm text-slate-200 mt-1">
                  {m.before} → <span className="text-emerald-300 font-bold">{m.after}</span>
                </div>
                <div className="text-[11px] font-mono text-cyan-300 mt-0.5">{m.cut}</div>
              </div>
            ))}
          </div>
          <p className="mt-3 text-xs text-slate-400">
            v2.1 adds bounded early-exit <code>expr_dag_size_bounded</code> and two-phase Pass 4 (draining single-use chains before multi-use inlining).
          </p>
        </div>
      )}
    </div>
  );
}

// ============================================================================
// ACT V: SURFACE .LEAN PARETO CURVE & AUTOMATED VS MATHEMATICAL REWRITING
// ============================================================================
function Act5SurfacePareto() {
  const [hoverRank, setHoverRank] = useState(0);

  return (
    <div className="space-y-4">
      <div className="grid grid-cols-1 lg:grid-cols-12 gap-4">
        {/* Pareto SVG */}
        <div className="lg:col-span-6 rounded-xl border border-slate-800 bg-[#0B1120] p-4">
          <div className="flex items-center justify-between mb-2">
            <span className="text-xs font-mono uppercase tracking-wider text-violet-300">
              grh-compact Pareto Tail (6,193 Thms / 58,826 Lines)
            </span>
            <span className="text-[11px] font-mono text-cyan-300">Top 500 (8.07%) = 42.13%</span>
          </div>

          <svg viewBox="0 0 460 190" className="w-full h-44 rounded-lg bg-[#070B14] border border-slate-800/80">
            <line x1="40" y1="160" x2="430" y2="160" stroke="#334155" />
            <line x1="40" y1="20" x2="40" y2="160" stroke="#334155" />
            {/* Cumulative Pareto curve */}
            <path
              d="M 40 160 Q 75 95 130 78 T 430 28"
              fill="none"
              stroke="#A78BFA"
              strokeWidth="2.5"
            />
            {/* Top 500 marker */}
            <line x1="108" y1="24" x2="108" y2="160" stroke="#22D3EE" strokeDasharray="4 3" />
            <circle cx="108" cy="86" r="5" fill="#22D3EE" />
            <text x="116" y="84" fill="#A5F3FC" fontSize="10" fontFamily="monospace">
              Top 500: 24,784 lines (42.13%)
            </text>
            <text x="45" y="176" fill="#94A3B8" fontSize="10" fontFamily="monospace">Rank 1</text>
            <text x="378" y="176" fill="#94A3B8" fontSize="10" fontFamily="monospace">Rank 6,193</text>
          </svg>

          <div className="mt-3 grid grid-cols-2 gap-2">
            {DATA.topParetoTheorems.map((t, idx) => (
              <div
                key={t.name}
                onMouseEnter={() => setHoverRank(idx)}
                className={`rounded-lg border px-2.5 py-1.5 text-xs font-mono cursor-default ${
                  hoverRank === idx ? 'border-violet-400 bg-violet-950/30' : 'border-slate-800 bg-[#070B14]'
                }`}
              >
                <div className="truncate text-slate-200">{t.name}</div>
                <div className="text-[11px] text-violet-300">{t.lines.toLocaleString()} lines</div>
              </div>
            ))}
          </div>
        </div>

        {/* Verified Solid Bars vs Dashed Projections */}
        <div className="lg:col-span-6 rounded-xl border border-slate-800 bg-[#0B1120] p-4 space-y-3">
          <div className="text-xs font-mono uppercase tracking-wider text-emerald-300">
            Verified Stock Lean v4.37.0-rc1 Results (Solid)
          </div>

          {[
            {
              title: 'Chapter Merge (14 → 5 community-rh modules)',
              val: '1,007 → 625 lines (−37.9%) · 3.12× faster (73.6s → 23.6s)',
              pct: 62,
              status: 'exit=0 · standard axioms',
              ok: true,
            },
            {
              title: 'Automated Dead-Step + Import Pruning (10 modules)',
              val: '−6.0% lines · −24.3% bytes (107 imports) · 0/111 1-liners',
              pct: 76,
              status: '24/24 exit=0',
              ok: true,
            },
            {
              title: 'Layer-5 Mathematical Rewriting (10/10 modules)',
              val: '3,185 → 2,093 lines (−34.3%) · 197.8 → 127.4 KB (−35.6%)',
              pct: 66,
              status: 'exit=0 (see caveats)',
              ok: true,
            },
            {
              title: 'grh-compact Staging Merge (796 → 68 files)',
              val: '1,402 → 406 imports (−71.0%) · 7.53 → 5.80 MB',
              pct: 77,
              status: 'NOT lake build-verified',
              ok: false,
            },
          ].map((b) => (
            <div key={b.title} className="rounded-lg bg-[#070B14] border border-slate-800 p-2.5">
              <div className="flex items-center justify-between gap-2 text-xs">
                <span className="font-semibold text-slate-200">{b.title}</span>
                <span className={`font-mono text-[10px] px-1.5 py-0.5 rounded ${b.ok ? 'bg-emerald-950/60 text-emerald-300' : 'bg-rose-950/60 text-rose-300'}`}>
                  {b.status}
                </span>
              </div>
              <div className="text-[11px] font-mono text-cyan-300 mt-0.5">{b.val}</div>
              <div className="mt-1.5 h-2 rounded bg-slate-900 overflow-hidden">
                <div className={`h-full ${b.ok ? 'bg-emerald-400' : 'bg-rose-400'}`} style={{ width: `${b.pct}%` }} />
              </div>
            </div>
          ))}

          {/* Unverified Engineering Projections (Explicitly Dashed) */}
          <div className="rounded-lg border-2 border-dashed border-amber-500/50 bg-amber-950/10 p-3">
            <div className="text-[11px] font-mono uppercase tracking-wider text-amber-300 mb-1.5">
              Unverified Engineering Projections (Conjecture Only)
            </div>
            <div className="grid grid-cols-3 gap-2 text-[11px] font-mono">
              <div className="bg-[#070B14] p-2 rounded border border-dashed border-slate-700">
                <div className="text-slate-400">Auto Scaling</div>
                <div className="text-amber-200">45k–55k LoC</div>
              </div>
              <div className="bg-[#070B14] p-2 rounded border border-dashed border-slate-700">
                <div className="text-slate-400">Parallel LLM</div>
                <div className="text-amber-200">35k–48k LoC</div>
              </div>
              <div className="bg-[#070B14] p-2 rounded border border-dashed border-slate-700">
                <div className="text-slate-400">Cross-Chapter</div>
                <div className="text-amber-200">15k–30k LoC</div>
              </div>
            </div>
          </div>
        </div>
      </div>

      {/* Adversarial Caveat Box */}
      <div className="rounded-xl border border-amber-700/40 bg-amber-950/15 px-4 py-2.5 text-xs text-slate-300">
        <strong className="text-amber-300">Adversarial Audit Caveats:</strong> No tool in the repo compares elaborated declaration types. The audit found a <code>haveI → letI</code> body change in <code>MatrixRegular.lean</code>, <code>public import</code> deletions in <code>7/10</code> modules, <code>0/10</code> <code>.sbih</code> preservation, a <code>2.14×</code> compile slowdown in <code>group_b</code>, and Lean compilation errors in unbuilt <code>grh-compact-deep</code>.
      </div>
    </div>
  );
}

// ============================================================================
// ACT VI: PROP PROOF IRRELEVANCE, EARLY CUTOFF & AMBIENT BLAST RADIUS
// ============================================================================
function Act6EarlyCutoff() {
  const [editMode, setEditMode] = useState('proof'); // 'proof' | 'def'

  const mods = [
    { name: 'CasBase', rebuilt: true },
    { name: 'CasMid', rebuilt: editMode === 'def' },
    { name: 'CasTop', rebuilt: editMode === 'def' },
    { name: 'CasApp', rebuilt: editMode === 'def' },
  ];

  return (
    <div className="space-y-4">
      <div className="grid grid-cols-1 lg:grid-cols-12 gap-4">
        <div className="lg:col-span-7 rounded-xl border border-slate-800 bg-[#0B1120] p-4">
          <div className="flex flex-wrap items-center justify-between gap-2 mb-3">
            <span className="text-xs font-mono uppercase tracking-wider text-cyan-300">
              Live Lean 4.37 4-Module Build-DAG Simulator
            </span>
            <div className="flex gap-2">
              <button
                onClick={() => setEditMode('proof')}
                className={`px-3 py-1.5 rounded-lg text-xs font-mono border ${
                  editMode === 'proof'
                    ? 'bg-emerald-950/60 border-emerald-400 text-emerald-200'
                    : 'bg-[#070B14] border-slate-700 text-slate-300'
                }`}
              >
                Edit Proof Body
              </button>
              <button
                onClick={() => setEditMode('def')}
                className={`px-3 py-1.5 rounded-lg text-xs font-mono border ${
                  editMode === 'def'
                    ? 'bg-amber-950/60 border-amber-400 text-amber-200'
                    : 'bg-[#070B14] border-slate-700 text-slate-300'
                }`}
              >
                Edit baseScale Def (3 → 7)
              </button>
            </div>
          </div>

          <div className="flex flex-col sm:flex-row items-center justify-between gap-2 py-5 px-3 rounded-lg bg-[#070B14] border border-slate-800">
            {mods.map((m, i) => (
              <React.Fragment key={m.name}>
                <div
                  className={`w-full sm:w-32 rounded-lg border p-3 text-center transition-all ${
                    m.rebuilt
                      ? editMode === 'proof'
                        ? 'border-cyan-400 bg-cyan-950/35'
                        : 'border-amber-400 bg-amber-950/35'
                      : 'border-emerald-500/60 bg-emerald-950/25'
                  }`}
                >
                  <div className="font-mono text-xs font-bold text-slate-100">{m.name}</div>
                  <div className={`text-[11px] font-mono mt-1 ${m.rebuilt ? 'text-amber-300' : 'text-emerald-300'}`}>
                    {m.rebuilt ? 'REBUILT' : 'SKIPPED (.sbih)'}
                  </div>
                </div>
                {i < mods.length - 1 && (
                  <span className="text-slate-500 font-mono text-sm">→</span>
                )}
              </React.Fragment>
            ))}
          </div>

          <div className="mt-3 grid grid-cols-2 gap-3 text-xs font-mono">
            <div className="rounded-lg bg-[#070B14] border border-slate-800 p-3">
              <div className="text-slate-400">Measured Outcome</div>
              <div className="text-emerald-300 font-bold mt-0.5">
                {editMode === 'proof' ? '1 rebuilt / 3 skipped (3.47× speedup)' : '4/4 rebuilt (SBIR-EXPORT-v1 invalidated)'}
              </div>
            </div>
            <div className="rounded-lg bg-[#070B14] border border-slate-800 p-3">
              <div className="text-slate-400">Elapsed Time (Lean v4.37.0-rc1)</div>
              <div className="text-cyan-300 font-bold mt-0.5">
                {editMode === 'proof' ? '1,262.85 ms' : '4,427.04 ms'}
              </div>
            </div>
          </div>
        </div>

        <div className="lg:col-span-5 space-y-3">
          <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-4">
            <div className="text-xs font-mono uppercase tracking-wider text-violet-300 mb-2">
              Synthetic 1,000-Module DAG Simulation (sbir-cas bench)
            </div>
            <div className="text-xs text-slate-300 space-y-1 font-mono">
              <div>Proof-body edits: <span className="text-emerald-300">876 → 50 rebuilds (17.52×)</span></div>
              <div>Signature edits: <span className="text-cyan-300">876 → 190 rebuilds (4.61×)</span></div>
              <div>Planner overhead: <span className="text-slate-200">4.77 ms</span> · Tests: <span className="text-emerald-300">13/13</span></div>
            </div>
            <p className="text-[11px] text-amber-200/80 mt-2">
              Explicitly a synthetic 1,000-module / 2,800-edge DAG simulation, complementing Lean 4’s built-in <code>module</code> system &amp; <code>.olean</code> <code>mmap</code>.
            </p>
          </div>

          <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-4">
            <div className="text-xs font-mono uppercase tracking-wider text-rose-300 mb-1.5">
              Ambient Blast Radius (silicon-strict-deps)
            </div>
            <div className="font-mono text-sm text-rose-200">
              142.8× – 342.7× excess loaded constants
            </div>
            <p className="text-[11px] text-slate-400 mt-1">
              <code>70k–84k</code> loaded vs. <code>211–492</code> referenced on <code>Init</code>-only <code>SiliconIR</code> modules (includes implicit <code>import Init</code> prelude). <code>Expr.getUsedConstants</code> cannot detect macro, notation, tactic, or <code>@[simp]</code> elaboration-only imports; <code>.sbih</code> is an unelaborated lexical hash requiring a full rebuild before release.
            </p>
          </div>
        </div>
      </div>
    </div>
  );
}

// ============================================================================
// ACT VII: STRICT TWO-PANEL TRUST BOUNDARY (TRACK A VS TRACK B)
// ============================================================================
function Act7TrustBoundary() {
  const [selectedByte, setSelectedByte] = useState(0);

  return (
    <div className="space-y-4">
      <div className="grid grid-cols-1 lg:grid-cols-2 gap-5">
        {/* LEFT PANEL: TRACK A (SBIR v1 Micro-TCB Prototype, 14 Small Certs) */}
        <div className="rounded-xl border border-amber-500/50 bg-[#0B1120] p-4 space-y-3">
          <div className="flex items-center justify-between gap-2">
            <span className="text-xs font-mono uppercase tracking-wider text-amber-300 flex items-center gap-1.5">
              <Cpu className="w-4 h-4" /> Track A — SBIR v1 Micro-TCB Prototype
            </span>
            <span className="text-[11px] font-mono px-2 py-0.5 rounded bg-amber-950/60 border border-amber-600/40 text-amber-200">
              Scope: 14 Small Certs ONLY
            </span>
          </div>

          {/* 16-Byte Binary Atom Register Inspector */}
          <div className="rounded-lg bg-[#070B14] border border-slate-800 p-3">
            <div className="text-[11px] font-mono text-cyan-300 mb-2">
              Interactive 16-Byte Float-Free Binary Atom Inspector
            </div>
            <div className="grid grid-cols-4 gap-2">
              {DATA.atomBytes.map((b, idx) => (
                <button
                  key={b.idx}
                  onClick={() => setSelectedByte(idx)}
                  className={`rounded border p-2 text-left font-mono transition-colors ${
                    selectedByte === idx
                      ? 'border-amber-400 bg-amber-950/30'
                      : 'border-slate-800 bg-[#0B1120] hover:border-slate-700'
                  }`}
                >
                  <div className="text-[10px] text-slate-400">Bytes {b.idx}</div>
                  <div className="text-[11px] text-amber-200 font-bold truncate">{b.field}</div>
                  <div className="text-[10px] text-cyan-300 mt-0.5">{b.hex}</div>
                </button>
              ))}
            </div>
            <p className="text-[11px] text-slate-300 mt-2">
              {DATA.atomBytes[selectedByte].desc}
            </p>
          </div>

          <div className="grid grid-cols-2 gap-2 text-[11px] font-mono">
            <div className="rounded bg-[#070B14] border border-slate-800 p-2">
              <div className="text-slate-400">Rust #![no_std] TCB</div>
              <div className="text-emerald-300">7,848 raw / 7,161 code LoC · 67/67</div>
            </div>
            <div className="rounded bg-[#070B14] border border-slate-800 p-2">
              <div className="text-slate-400">C99 / CBMC / Kani</div>
              <div className="text-emerald-300">CBMC 12/12 (bounded) · Kani 3/3</div>
            </div>
            <div className="rounded bg-[#070B14] border border-slate-800 p-2">
              <div className="text-slate-400">Coq 8.18 / Lean 4.37</div>
              <div className="text-cyan-300">Coq 9/9 (4-step) · Lean 26/26 (abstract)</div>
            </div>
            <div className="rounded bg-[#070B14] border border-slate-800 p-2">
              <div className="text-slate-400">RX 7900 XTX GPU (Partial)</div>
              <div className="text-amber-300">157.2k certs/s · 0 mismatches</div>
            </div>
          </div>

          <p className="text-[11px] text-slate-400 leading-relaxed">
            <strong>Honest Scope:</strong> Rust &amp; C99 are full checkers; Python &amp; C++/GPU are partial evaluators (<code>E_EVAL</code>/<code>C_EVAL</code>/<code>C_REFL</code>/<code>W_NAT_OP</code>, returning <code>INCONCLUSIVE</code> on typing steps). <code>sbir-cli --arena</code> (20/20 tests) is a structural pre-screen that never accepts.
          </p>
        </div>

        {/* RIGHT PANEL: TRACK B (Full RH Export Verification) */}
        <div className="rounded-xl border border-emerald-500/50 bg-[#0B1120] p-4 flex flex-col justify-between space-y-3">
          <div className="space-y-3">
            <div className="flex items-center justify-between gap-2">
              <span className="text-xs font-mono uppercase tracking-wider text-emerald-300 flex items-center gap-1.5">
                <ShieldCheck className="w-4 h-4" /> Track B — Full RH Verification
              </span>
              <span className="text-[11px] font-mono px-2 py-0.5 rounded bg-emerald-950/60 border border-emerald-600/40 text-emerald-200">
                0 Added TCB LoC
              </span>
            </div>

            <div className="rounded-lg bg-[#070B14] border border-slate-800 p-3 space-y-2">
              <div className="text-xs font-semibold text-slate-100">
                Checked Solely by Stock Unmodified <code className="text-cyan-300">con-ron</code>
              </div>
              <div className="grid grid-cols-2 gap-2 text-[11px] font-mono">
                <div className="p-2 rounded bg-[#0B1120] border border-slate-800">
                  <div className="text-slate-400">Verdict</div>
                  <div className="text-emerald-300 font-bold">exit=0 (--verified --compare)</div>
                </div>
                <div className="p-2 rounded bg-[#0B1120] border border-slate-800">
                  <div className="text-slate-400">Challenge Slice</div>
                  <div className="text-cyan-300 font-bold">51,692 decls · 5 RH/GRH thms</div>
                </div>
              </div>
              <div className="text-[11px] font-mono text-amber-200">
                Axioms: {'{propext, Classical.choice, Quot.sound}'}
              </div>
            </div>
          </div>

          <div className="rounded-lg border border-amber-700/40 bg-amber-950/15 p-3 text-[11px] text-slate-300">
            <strong className="text-amber-300">Reproducibility Caveat:</strong> <code>con-ron</code> logs, input SHA-256, and the <code>con-ron</code> commit are not stored in this repository (<code>aws/run_rh_spine_aws.sh</code> clones <code>con-ron</code> at HEAD).
          </div>
        </div>
      </div>

      {/* Prior Art Citations */}
      <div className="rounded-xl border border-slate-800 bg-[#0B1120] p-4">
        <div className="text-xs font-mono uppercase tracking-wider text-slate-300 mb-2.5 flex items-center gap-1.5">
          <BookOpen className="w-3.5 h-3.5 text-cyan-300" /> Prior Art &amp; Literature Foundations
        </div>
        <div className="grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-3 gap-2.5">
          {DATA.priorArt.map((p) => (
            <div key={p.title} className="rounded-lg bg-[#070B14] border border-slate-800 p-2.5">
              <div className="text-xs font-semibold text-cyan-200">{p.title}</div>
              <div className="text-[10px] font-mono text-violet-300">{p.ref}</div>
              <div className="text-[11px] text-slate-400 mt-1">{p.desc}</div>
            </div>
          ))}
        </div>
      </div>
    </div>
  );
}

// ============================================================================
// MAIN ROOT COMPONENT
// ============================================================================
export default function RHProofCompression() {
  const [act, setAct] = useState(0);
  const [playing, setPlaying] = useState(false);
  const [lens, setLens] = useState('systems'); // 'math' | 'systems'

  const nextAct = useCallback(() => setAct((a) => (a + 1) % DATA.acts.length), []);
  const prevAct = useCallback(() => setAct((a) => (a - 1 + DATA.acts.length) % DATA.acts.length), []);

  // Cinematic Auto-Play
  useEffect(() => {
    if (!playing) return;
    const id = setInterval(nextAct, 7500);
    return () => clearInterval(id);
  }, [playing, nextAct]);

  // Keyboard Navigation
  useEffect(() => {
    const onKey = (e) => {
      const tag = e.target?.tagName?.toLowerCase();
      if (tag === 'input' || tag === 'textarea' || tag === 'button') {
        if (e.key === ' ') return;
      }
      if (e.key === 'ArrowRight') nextAct();
      else if (e.key === 'ArrowLeft') prevAct();
      else if (e.key === ' ') {
        e.preventDefault();
        setPlaying((p) => !p);
      }
    };
    window.addEventListener('keydown', onKey);
    return () => window.removeEventListener('keydown', onKey);
  }, [nextAct, prevAct]);

  const currentAct = useMemo(() => DATA.acts[act], [act]);

  return (
    <div className="min-h-screen bg-[#070B14] text-slate-100 font-sans selection:bg-cyan-500/30">
      <div className="max-w-7xl mx-auto px-4 py-5 space-y-5">
        {/* Header Bar */}
        <header className="rounded-2xl border border-slate-800 bg-[#0B1120]/90 p-4 flex flex-col lg:flex-row lg:items-center lg:justify-between gap-4">
          <div>
            <div className="flex items-center gap-2 text-[11px] font-mono uppercase tracking-widest text-cyan-300">
              <Activity className="w-3.5 h-3.5" /> Blackboard Meets Silicon Die · Lean 4 Proof Engineering
            </div>
            <h1 className="text-lg sm:text-xl font-bold text-slate-50 mt-1">
              Kernel-Level Compression &amp; Verification of Large Lean 4 Formalizations
            </h1>
          </div>

          <div className="flex flex-wrap items-center gap-2">
            {/* Mathematician / Systems Lens Toggle */}
            <button
              onClick={() => setLens((l) => (l === 'math' ? 'systems' : 'math'))}
              className="flex items-center gap-1.5 px-3 py-1.5 rounded-lg border border-violet-500/40 bg-violet-950/30 text-xs font-mono text-violet-200 hover:border-violet-400"
            >
              <Eye className="w-3.5 h-3.5" />
              Lens: {lens === 'math' ? 'Mathematician' : 'Systems'}
            </button>

            {/* Play / Pause Cinematic Tour */}
            <button
              onClick={() => setPlaying((p) => !p)}
              className={`flex items-center gap-1.5 px-3 py-1.5 rounded-lg border text-xs font-mono ${
                playing
                  ? 'border-emerald-400 bg-emerald-950/40 text-emerald-200'
                  : 'border-cyan-500/40 bg-cyan-950/30 text-cyan-200'
              }`}
            >
              {playing ? <Pause className="w-3.5 h-3.5" /> : <Play className="w-3.5 h-3.5" />}
              {playing ? 'Pause Tour' : 'Play Tour'}
            </button>

            <div className="flex items-center gap-1">
              <button
                onClick={prevAct}
                aria-label="Previous Act"
                className="p-1.5 rounded-lg border border-slate-800 bg-[#070B14] text-slate-300 hover:border-slate-600"
              >
                <ChevronLeft className="w-4 h-4" />
              </button>
              <button
                onClick={nextAct}
                aria-label="Next Act"
                className="p-1.5 rounded-lg border border-slate-800 bg-[#070B14] text-slate-300 hover:border-slate-600"
              >
                <ChevronRight className="w-4 h-4" />
              </button>
            </div>
          </div>
        </header>

        {/* 7-Act Navigation Rail */}
        <nav className="grid grid-cols-2 sm:grid-cols-4 lg:grid-cols-7 gap-2">
          {DATA.acts.map((a) => (
            <button
              key={a.id}
              onClick={() => setAct(a.id)}
              className={`px-3 py-2 rounded-xl border text-left transition-all ${
                act === a.id
                  ? 'border-cyan-400 bg-cyan-950/35 text-cyan-100 shadow-sm shadow-cyan-500/10'
                  : 'border-slate-800 bg-[#0B1120] text-slate-400 hover:border-slate-700 hover:text-slate-200'
              }`}
            >
              <div className="text-[10px] font-mono text-cyan-400">ACT {a.num}</div>
              <div className="text-xs font-semibold truncate">{a.short}</div>
            </button>
          ))}
        </nav>

        {/* Active Act Banner */}
        <div className="flex items-center justify-between px-1">
          <h2 className="text-base sm:text-lg font-semibold text-slate-100 flex items-center gap-2">
            <Zap className="w-4 h-4 text-amber-400" />
            Act {currentAct.num}: {currentAct.title}
          </h2>
          <span className="text-[11px] font-mono text-slate-500 hidden sm:inline">
            Keys: ← / → navigate · Space play/pause
          </span>
        </div>

        {/* Act Body */}
        <main>
          {act === 0 && <Act1Analytic lens={lens} />}
          {act === 1 && <Act2DeBruijn lens={lens} />}
          {act === 2 && <Act3GolfVsStructure lens={lens} />}
          {act === 3 && <Act4KernelSpine lens={lens} />}
          {act === 4 && <Act5SurfacePareto />}
          {act === 5 && <Act6EarlyCutoff />}
          {act === 6 && <Act7TrustBoundary />}
        </main>
      </div>
    </div>
  );
}
