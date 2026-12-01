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
type ParseCnfResult = Result<(ClauseDb, usize, usize), (usize, String)>;

fn parse_dimacs_cnf(cnf_text: &str) -> ParseCnfResult {
    let mut clauses: BTreeMap<u64, Vec<i64>> = BTreeMap::new();
    let mut cur: Vec<i64> = Vec::new();
    let mut next_id: u64 = 1;
    let mut saw_header = false;
    let mut declared_vars: usize = 0;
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
            let nvars: usize = parts[2]
                .parse()
                .map_err(|_| (line_no, format!("invalid nvars in header: {}", parts[2])))?;
            let nclauses: usize = parts[3]
                .parse()
                .map_err(|_| (line_no, format!("invalid nclauses in header: {}", parts[3])))?;
            saw_header = true;
            declared_vars = nvars;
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
    Ok((clauses, declared_vars, count))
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

fn hex_encode_32(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn hex_decode_32(s: &str) -> Result<[u8; 32], String> {
    if s.len() != 64 {
        return Err(format!("expected 64 hex chars, got {}", s.len()));
    }
    let bytes = s.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = (bytes[2 * i] as char)
            .to_digit(16)
            .ok_or_else(|| format!("invalid hex digit in {}", s))?;
        let lo = (bytes[2 * i + 1] as char)
            .to_digit(16)
            .ok_or_else(|| format!("invalid hex digit in {}", s))?;
        out[i] = ((hi << 4) | lo) as u8;
    }
    Ok(out)
}

/// Canonical resumable LRAT chunk-boundary snapshot with SHA-256 integrity commitment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LratSnapshot {
    pub cnf_sha256: [u8; 32],
    pub prev_chunk_sha256: [u8; 32],
    pub chunk_index: u64,
    pub formula_clauses: usize,
    pub clauses_added: usize,
    pub deletions_applied: usize,
    pub rat_steps: usize,
    pub compactions: usize,
    pub empty_clause_id: Option<u64>,
    pub live_clauses: ClauseDb,
    pub state_sha256: [u8; 32],
}

impl LratSnapshot {
    /// Compute canonical SHA-256 over all snapshot fields and sorted live clauses.
    pub fn compute_state_sha256(&self) -> [u8; 32] {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(b"SBIR_LRAT_SNAPSHOT_V1\0");
        buf.extend_from_slice(&self.cnf_sha256);
        buf.extend_from_slice(&self.prev_chunk_sha256);
        buf.extend_from_slice(&self.chunk_index.to_le_bytes());
        buf.extend_from_slice(&(self.formula_clauses as u64).to_le_bytes());
        buf.extend_from_slice(&(self.clauses_added as u64).to_le_bytes());
        buf.extend_from_slice(&(self.deletions_applied as u64).to_le_bytes());
        buf.extend_from_slice(&(self.rat_steps as u64).to_le_bytes());
        buf.extend_from_slice(&(self.compactions as u64).to_le_bytes());
        match self.empty_clause_id {
            Some(id) => {
                buf.push(1);
                buf.extend_from_slice(&id.to_le_bytes());
            }
            None => buf.push(0),
        }
        buf.extend_from_slice(&(self.live_clauses.len() as u64).to_le_bytes());
        for (&cid, lits) in &self.live_clauses {
            buf.extend_from_slice(&cid.to_le_bytes());
            buf.extend_from_slice(&(lits.len() as u64).to_le_bytes());
            for &lit in lits {
                buf.extend_from_slice(&lit.to_le_bytes());
            }
        }
        sha256(&buf)
    }

    pub fn verify_integrity(&self) -> Result<(), String> {
        let expected = self.compute_state_sha256();
        if expected != self.state_sha256 {
            return Err(format!(
                "snapshot SHA-256 mismatch: stored {}, computed {}",
                hex_encode_32(&self.state_sha256),
                hex_encode_32(&expected)
            ));
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        use std::fmt::Write;
        let mut out = String::new();
        let _ = writeln!(&mut out, "SBIR_LRAT_SNAPSHOT_V1");
        let _ = writeln!(&mut out, "cnf_sha256 {}", hex_encode_32(&self.cnf_sha256));
        let _ = writeln!(
            &mut out,
            "prev_chunk_sha256 {}",
            hex_encode_32(&self.prev_chunk_sha256)
        );
        let _ = writeln!(&mut out, "chunk_index {}", self.chunk_index);
        let _ = writeln!(&mut out, "formula_clauses {}", self.formula_clauses);
        let _ = writeln!(&mut out, "clauses_added {}", self.clauses_added);
        let _ = writeln!(&mut out, "deletions_applied {}", self.deletions_applied);
        let _ = writeln!(&mut out, "rat_steps {}", self.rat_steps);
        let _ = writeln!(&mut out, "compactions {}", self.compactions);
        match self.empty_clause_id {
            Some(id) => {
                let _ = writeln!(&mut out, "empty_clause_id {}", id);
            }
            None => {
                let _ = writeln!(&mut out, "empty_clause_id none");
            }
        }
        let _ = writeln!(&mut out, "live_count {}", self.live_clauses.len());
        for (&cid, lits) in &self.live_clauses {
            let _ = write!(&mut out, "{}", cid);
            for &lit in lits {
                let _ = write!(&mut out, " {}", lit);
            }
            let _ = writeln!(&mut out, " 0");
        }
        let _ = writeln!(&mut out, "state_sha256 {}", hex_encode_32(&self.state_sha256));
        out.into_bytes()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes)
            .map_err(|_| "snapshot is not valid UTF-8".to_string())?;
        let mut lines = text.lines();
        let header = lines
            .next()
            .ok_or_else(|| "empty snapshot file".to_string())?;
        if header.trim() != "SBIR_LRAT_SNAPSHOT_V1" {
            return Err(format!("unexpected snapshot header: {}", header));
        }

        fn next_kv<'a>(
            lines: &mut std::str::Lines<'a>,
            key: &str,
        ) -> Result<&'a str, String> {
            let line = lines
                .next()
                .ok_or_else(|| format!("truncated snapshot: expected {}", key))?;
            let mut parts = line.split_whitespace();
            let k = parts.next().unwrap_or("");
            let v = parts
                .next()
                .ok_or_else(|| format!("missing value for {}", key))?;
            if k != key || parts.next().is_some() {
                return Err(format!("malformed snapshot field (expected {}): {}", key, line));
            }
            Ok(v)
        }

        let cnf_sha256 = hex_decode_32(next_kv(&mut lines, "cnf_sha256")?)?;
        let prev_chunk_sha256 = hex_decode_32(next_kv(&mut lines, "prev_chunk_sha256")?)?;
        let chunk_index: u64 = next_kv(&mut lines, "chunk_index")?
            .parse()
            .map_err(|_| "invalid chunk_index".to_string())?;
        let formula_clauses: usize = next_kv(&mut lines, "formula_clauses")?
            .parse()
            .map_err(|_| "invalid formula_clauses".to_string())?;
        let clauses_added: usize = next_kv(&mut lines, "clauses_added")?
            .parse()
            .map_err(|_| "invalid clauses_added".to_string())?;
        let deletions_applied: usize = next_kv(&mut lines, "deletions_applied")?
            .parse()
            .map_err(|_| "invalid deletions_applied".to_string())?;
        let rat_steps: usize = next_kv(&mut lines, "rat_steps")?
            .parse()
            .map_err(|_| "invalid rat_steps".to_string())?;
        let compactions: usize = next_kv(&mut lines, "compactions")?
            .parse()
            .map_err(|_| "invalid compactions".to_string())?;
        let empty_raw = next_kv(&mut lines, "empty_clause_id")?;
        let empty_clause_id = if empty_raw == "none" {
            None
        } else {
            Some(
                empty_raw
                    .parse::<u64>()
                    .map_err(|_| "invalid empty_clause_id".to_string())?,
            )
        };
        let live_count: usize = next_kv(&mut lines, "live_count")?
            .parse()
            .map_err(|_| "invalid live_count".to_string())?;

        let mut live_clauses: ClauseDb = BTreeMap::new();
        let mut prev_cid: Option<u64> = None;
        for i in 0..live_count {
            let line = lines.next().ok_or_else(|| {
                format!("truncated snapshot: expected {} live clauses, got {}", live_count, i)
            })?;
            let tokens: Vec<&str> = line.split_whitespace().collect();
            if tokens.len() < 2 {
                return Err(format!("malformed snapshot clause row: {}", line));
            }
            let cid: u64 = tokens[0]
                .parse()
                .map_err(|_| format!("invalid snapshot clause id: {}", tokens[0]))?;
            if let Some(prev) = prev_cid {
                if cid <= prev {
                    return Err(format!(
                        "snapshot clause ids not strictly ascending: {} after {}",
                        cid, prev
                    ));
                }
            }
            prev_cid = Some(cid);
            let mut lits: Vec<i64> = Vec::with_capacity(tokens.len() - 2);
            let mut saw_zero = false;
            for &tok in &tokens[1..] {
                let lit: i64 = tok
                    .parse()
                    .map_err(|_| format!("invalid snapshot literal: {}", tok))?;
                if lit == 0 {
                    saw_zero = true;
                    break;
                }
                lits.push(lit);
            }
            if !saw_zero || lits.len() + 2 != tokens.len() {
                return Err(format!("snapshot clause {} missing trailing 0", cid));
            }
            live_clauses.insert(cid, lits);
        }

        let state_sha256 = hex_decode_32(next_kv(&mut lines, "state_sha256")?)?;
        if lines.next().is_some() {
            return Err("trailing data after state_sha256 in snapshot".to_string());
        }

        let snap = Self {
            cnf_sha256,
            prev_chunk_sha256,
            chunk_index,
            formula_clauses,
            clauses_added,
            deletions_applied,
            rat_steps,
            compactions,
            empty_clause_id,
            live_clauses,
            state_sha256,
        };
        snap.verify_integrity()?;
        Ok(snap)
    }
}

/// Incremental, resumable LRAT checker state with chunk-boundary live-clause compaction.
#[derive(Debug, Clone)]
pub struct LratCheckerState {
    pub cnf_sha256: [u8; 32],
    pub prev_chunk_sha256: [u8; 32],
    pub chunk_index: u64,
    pub formula_clauses: usize,
    pub clauses_added: usize,
    pub deletions_applied: usize,
    pub rat_steps: usize,
    pub compactions: usize,
    pub deleted_since_compact: usize,
    pub empty_clause_id: Option<u64>,
    pub db: ClauseDb,
}

impl LratCheckerState {
    pub fn from_cnf(cnf_bytes: &[u8]) -> Result<Self, (usize, String)> {
        let cnf_sha = sha256(cnf_bytes);
        let cnf_text = std::str::from_utf8(cnf_bytes)
            .map_err(|_| (0, "CNF input is not valid UTF-8".to_string()))?;
        let (db, _nvars, formula_clauses) = parse_dimacs_cnf(cnf_text)?;
        Ok(Self {
            cnf_sha256: cnf_sha,
            prev_chunk_sha256: [0u8; 32],
            chunk_index: 0,
            formula_clauses,
            clauses_added: 0,
            deletions_applied: 0,
            rat_steps: 0,
            compactions: 0,
            deleted_since_compact: 0,
            empty_clause_id: None,
            db,
        })
    }

    pub fn from_snapshot(snap: LratSnapshot) -> Result<Self, String> {
        snap.verify_integrity()?;
        Ok(Self {
            cnf_sha256: snap.cnf_sha256,
            prev_chunk_sha256: snap.prev_chunk_sha256,
            chunk_index: snap.chunk_index,
            formula_clauses: snap.formula_clauses,
            clauses_added: snap.clauses_added,
            deletions_applied: snap.deletions_applied,
            rat_steps: snap.rat_steps,
            compactions: snap.compactions,
            deleted_since_compact: 0,
            empty_clause_id: snap.empty_clause_id,
            db: snap.live_clauses,
        })
    }

    /// Compact internal clause storage at a chunk boundary so resident memory
    /// scales strictly with currently live clauses while preserving active IDs.
    pub fn compact_boundary(&mut self) -> usize {
        let purged = self.deleted_since_compact;
        let mut compacted: ClauseDb = BTreeMap::new();
        for (cid, mut lits) in std::mem::take(&mut self.db) {
            lits.shrink_to_fit();
            compacted.insert(cid, lits);
        }
        self.db = compacted;
        self.deleted_since_compact = 0;
        self.compactions += 1;
        purged
    }

    pub fn to_snapshot(&self) -> LratSnapshot {
        let mut snap = LratSnapshot {
            cnf_sha256: self.cnf_sha256,
            prev_chunk_sha256: self.prev_chunk_sha256,
            chunk_index: self.chunk_index,
            formula_clauses: self.formula_clauses,
            clauses_added: self.clauses_added,
            deletions_applied: self.deletions_applied,
            rat_steps: self.rat_steps,
            compactions: self.compactions,
            empty_clause_id: self.empty_clause_id,
            live_clauses: self.db.clone(),
            state_sha256: [0u8; 32],
        };
        snap.state_sha256 = snap.compute_state_sha256();
        snap
    }

    /// Process one LRAT chunk (zero or more lines), updating the live clause DB
    /// and rolling chunk commitment hash.
    pub fn step_chunk(&mut self, chunk_bytes: &[u8]) -> Result<(), (usize, String)> {
        let lrat_text = std::str::from_utf8(chunk_bytes)
            .map_err(|_| (0, "LRAT proof is not valid UTF-8".to_string()))?;

        // Chain chunk hash: H(prev_chunk_sha256 || chunk_bytes)
        let mut hash_in = Vec::with_capacity(32 + chunk_bytes.len());
        hash_in.extend_from_slice(&self.prev_chunk_sha256);
        hash_in.extend_from_slice(chunk_bytes);
        self.prev_chunk_sha256 = sha256(&hash_in);
        self.chunk_index += 1;

        for (idx, raw_line) in lrat_text.lines().enumerate() {
            let line_no = idx + 1;
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('c') {
                continue;
            }
            let tokens: Vec<&str> = line.split_whitespace().collect();
            if tokens.len() < 2 {
                return Err((line_no, "malformed LRAT line (too few tokens)".to_string()));
            }
            let step_id: u64 = match tokens[0].parse() {
                Ok(id) if id > 0 => id,
                _ => {
                    return Err((
                        line_no,
                        format!("invalid LRAT clause/step id: {}", tokens[0]),
                    ))
                }
            };

            // Deletion line: `<id> d <del1> ... <delk> 0`
            if tokens[1] == "d" {
                let mut saw_zero = false;
                for &tok in &tokens[2..] {
                    let del_id: u64 = tok
                        .parse()
                        .map_err(|_| (line_no, format!("invalid deletion clause id: {}", tok)))?;
                    if del_id == 0 {
                        saw_zero = true;
                        break;
                    }
                    if self.db.remove(&del_id).is_none() {
                        return Err((
                            line_no,
                            format!("attempted to delete non-existent clause id {}", del_id),
                        ));
                    }
                    self.deletions_applied += 1;
                    self.deleted_since_compact += 1;
                }
                if !saw_zero {
                    return Err((line_no, "deletion line missing terminating 0".to_string()));
                }
                continue;
            }

            // Addition line: `<id> <lit1> ... <litk> 0 <hint1> ... <hintm> 0`
            if self.db.contains_key(&step_id) {
                return Err((line_no, format!("duplicate clause id {}", step_id)));
            }

            let mut clause: Vec<i64> = Vec::new();
            let mut pos = 1;
            let mut found_clause_end = false;
            while pos < tokens.len() {
                let lit: i64 = tokens[pos]
                    .parse()
                    .map_err(|_| (line_no, format!("invalid literal in LRAT clause: {}", tokens[pos])))?;
                pos += 1;
                if lit == 0 {
                    found_clause_end = true;
                    break;
                }
                clause.push(lit);
            }
            if !found_clause_end {
                return Err((line_no, "LRAT clause missing terminating 0".to_string()));
            }

            let mut hints: Vec<i64> = Vec::new();
            let mut found_hints_end = false;
            while pos < tokens.len() {
                let h: i64 = tokens[pos]
                    .parse()
                    .map_err(|_| (line_no, format!("invalid hint id in LRAT line: {}", tokens[pos])))?;
                pos += 1;
                if h == 0 {
                    found_hints_end = true;
                    break;
                }
                hints.push(h);
            }
            if !found_hints_end || pos != tokens.len() {
                return Err((
                    line_no,
                    "LRAT hints missing terminating 0 or trailing garbage".to_string(),
                ));
            }

            let first_neg = hints.iter().position(|&h| h < 0);
            let rup_hints = match first_neg {
                Some(i) => &hints[..i],
                None => &hints[..],
            };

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
                    let hc = self.db.get(&cid).ok_or_else(|| {
                        (
                            line_no,
                            format!("RUP hint references missing/deleted clause {}", cid),
                        )
                    })?;
                    match check_rup_hint(hc, &base_true) {
                        Ok(None) => {
                            rup_conflict = true;
                            break;
                        }
                        Ok(Some(unit_lit)) => {
                            base_true.insert(unit_lit);
                        }
                        Err(e) => {
                            return Err((line_no, format!("RUP hint {} failed: {}", cid, e)));
                        }
                    }
                }

                if let Some(neg_start) = first_neg {
                    if clause.is_empty() {
                        return Err((
                            line_no,
                            "RAT hints are illegal on the empty clause".to_string(),
                        ));
                    }
                    let pivot = clause[0];
                    let neg_pivot = -pivot;
                    let mut covered_rat_clauses: BTreeSet<u64> = BTreeSet::new();
                    let mut i = neg_start;
                    while i < hints.len() {
                        let h = hints[i];
                        if h >= 0 {
                            return Err((
                                line_no,
                                format!("expected negative RAT clause id, got {}", h),
                            ));
                        }
                        let rat_cid = (-h) as u64;
                        let rat_clause = self.db.get(&rat_cid).ok_or_else(|| {
                            (
                                line_no,
                                format!("RAT hint references missing/deleted clause {}", rat_cid),
                            )
                        })?;
                        if !rat_clause.contains(&neg_pivot) {
                            return Err((
                                line_no,
                                format!(
                                    "RAT clause {} does not contain negated pivot {}",
                                    rat_cid, neg_pivot
                                ),
                            ));
                        }
                        covered_rat_clauses.insert(rat_cid);
                        i += 1;

                        let mut sub_hints: Vec<u64> = Vec::new();
                        while i < hints.len() && hints[i] > 0 {
                            sub_hints.push(hints[i] as u64);
                            i += 1;
                        }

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
                                let hc = self.db.get(&sub_cid).ok_or_else(|| {
                                    (
                                        line_no,
                                        format!(
                                            "RAT sub-hint references missing/deleted clause {}",
                                            sub_cid
                                        ),
                                    )
                                })?;
                                match check_rup_hint(hc, &local_true) {
                                    Ok(None) => {
                                        rat_conflict = true;
                                        break;
                                    }
                                    Ok(Some(unit_lit)) => {
                                        local_true.insert(unit_lit);
                                    }
                                    Err(e) => {
                                        return Err((
                                            line_no,
                                            format!(
                                                "RAT sub-hint {} for clause {} failed: {}",
                                                sub_cid, rat_cid, e
                                            ),
                                        ));
                                    }
                                }
                            }
                            if !rat_conflict {
                                return Err((
                                    line_no,
                                    format!(
                                        "RAT resolvent with clause {} did not reach conflict",
                                        rat_cid
                                    ),
                                ));
                            }
                        }
                    }
                    for (&cid, c) in &self.db {
                        if c.contains(&neg_pivot) && !covered_rat_clauses.contains(&cid) {
                            return Err((
                                line_no,
                                format!(
                                    "RAT step missed active clause {} containing negated pivot {}",
                                    cid, neg_pivot
                                ),
                            ));
                        }
                    }
                    self.rat_steps += 1;
                } else if !rup_conflict {
                    return Err((
                        line_no,
                        format!("clause {} did not reach conflict via RUP hints", step_id),
                    ));
                }
            }

            let is_empty = clause.is_empty();
            self.db.insert(step_id, clause);
            self.clauses_added += 1;
            if is_empty {
                self.empty_clause_id = Some(step_id);
                break;
            }
        }
        Ok(())
    }
}

/// Verify an ASCII LRAT proof against a DIMACS CNF formula.
pub fn verify_lrat(cnf_bytes: &[u8], lrat_bytes: &[u8]) -> LratVerdict {
    let lrat_sha = sha256(lrat_bytes);
    let mut state = match LratCheckerState::from_cnf(cnf_bytes) {
        Ok(s) => s,
        Err((line, reason)) => return LratVerdict::Reject { line, reason },
    };
    if let Err((line, reason)) = state.step_chunk(lrat_bytes) {
        return LratVerdict::Reject { line, reason };
    }
    match state.empty_clause_id {
        Some(eid) => LratVerdict::Accept(LratReceipt {
            formula_clauses: state.formula_clauses,
            clauses_added: state.clauses_added,
            deletions_applied: state.deletions_applied,
            rat_steps: state.rat_steps,
            empty_clause_id: eid,
            cnf_sha256: state.cnf_sha256,
            lrat_sha256: lrat_sha,
        }),
        None => LratVerdict::Reject {
            line: 0,
            reason: "LRAT proof terminated without deriving the empty clause (0)".to_string(),
        },
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChunkMode {
    Start,
    Mid,
    Finish,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChunkVerdict {
    Snapshot(LratSnapshot),
    Accept(LratReceipt),
    Reject { line: usize, reason: String },
}

/// Verify a single resumable LRAT proof chunk (`start | mid | finish`) with
/// boundary compaction and SHA-256 snapshot integrity checking.
pub fn verify_lrat_chunk(
    mode: ChunkMode,
    cnf_bytes: Option<&[u8]>,
    in_snap_bytes: Option<&[u8]>,
    chunk_bytes: &[u8],
) -> ChunkVerdict {
    let mut state = match mode {
        ChunkMode::Start => {
            if in_snap_bytes.is_some() {
                return ChunkVerdict::Reject {
                    line: 0,
                    reason: "start mode does not accept an input snapshot".to_string(),
                };
            }
            let cnf = match cnf_bytes {
                Some(b) => b,
                None => {
                    return ChunkVerdict::Reject {
                        line: 0,
                        reason: "start mode requires --cnf <formula.cnf>".to_string(),
                    }
                }
            };
            match LratCheckerState::from_cnf(cnf) {
                Ok(s) => s,
                Err((line, reason)) => return ChunkVerdict::Reject { line, reason },
            }
        }
        ChunkMode::Mid | ChunkMode::Finish => {
            let snap_bytes = match in_snap_bytes {
                Some(b) => b,
                None => {
                    return ChunkVerdict::Reject {
                        line: 0,
                        reason: "mid/finish mode requires --in-snap <snapshot>".to_string(),
                    }
                }
            };
            let snap = match LratSnapshot::from_bytes(snap_bytes) {
                Ok(s) => s,
                Err(reason) => return ChunkVerdict::Reject { line: 0, reason },
            };
            if let Some(cnf) = cnf_bytes {
                if sha256(cnf) != snap.cnf_sha256 {
                    return ChunkVerdict::Reject {
                        line: 0,
                        reason: "snapshot CNF SHA-256 does not match supplied CNF".to_string(),
                    };
                }
            }
            match LratCheckerState::from_snapshot(snap) {
                Ok(s) => s,
                Err(reason) => return ChunkVerdict::Reject { line: 0, reason },
            }
        }
    };

    if let Err((line, reason)) = state.step_chunk(chunk_bytes) {
        return ChunkVerdict::Reject { line, reason };
    }
    state.compact_boundary();

    match mode {
        ChunkMode::Start | ChunkMode::Mid => ChunkVerdict::Snapshot(state.to_snapshot()),
        ChunkMode::Finish => match state.empty_clause_id {
            Some(eid) => ChunkVerdict::Accept(LratReceipt {
                formula_clauses: state.formula_clauses,
                clauses_added: state.clauses_added,
                deletions_applied: state.deletions_applied,
                rat_steps: state.rat_steps,
                empty_clause_id: eid,
                cnf_sha256: state.cnf_sha256,
                lrat_sha256: state.prev_chunk_sha256,
            }),
            None => ChunkVerdict::Reject {
                line: 0,
                reason: "finish chunk terminated without deriving the empty clause (0)".to_string(),
            },
        },
    }
}

/// Streaming multi-chunk LRAT verification: splits `lrat_bytes` into chunks of
/// `chunk_lines` lines, compacting and SHA-256 snapshotting at every boundary.
pub fn verify_lrat_chunked(
    cnf_bytes: &[u8],
    lrat_bytes: &[u8],
    chunk_lines: usize,
) -> LratVerdict {
    if chunk_lines == 0 {
        return LratVerdict::Reject {
            line: 0,
            reason: "--chunk-lines must be >= 1".to_string(),
        };
    }
    let lrat_sha = sha256(lrat_bytes);
    let lrat_text = match std::str::from_utf8(lrat_bytes) {
        Ok(s) => s,
        Err(_) => {
            return LratVerdict::Reject {
                line: 0,
                reason: "LRAT proof is not valid UTF-8".to_string(),
            }
        }
    };
    let all_lines: Vec<&str> = lrat_text.lines().collect();
    if all_lines.len() <= chunk_lines {
        return verify_lrat(cnf_bytes, lrat_bytes);
    }

    let chunks: Vec<String> = all_lines
        .chunks(chunk_lines)
        .map(|slice| {
            let mut s = slice.join("\n");
            s.push('\n');
            s
        })
        .collect();

    let mut snap_bytes: Vec<u8> = Vec::new();
    for (idx, chunk) in chunks.iter().enumerate() {
        let mode = if idx == 0 {
            ChunkMode::Start
        } else if idx + 1 == chunks.len() {
            ChunkMode::Finish
        } else {
            ChunkMode::Mid
        };
        let res = match mode {
            ChunkMode::Start => verify_lrat_chunk(mode, Some(cnf_bytes), None, chunk.as_bytes()),
            ChunkMode::Mid | ChunkMode::Finish => {
                verify_lrat_chunk(mode, Some(cnf_bytes), Some(&snap_bytes), chunk.as_bytes())
            }
        };
        match res {
            ChunkVerdict::Snapshot(snap) => {
                snap_bytes = snap.to_bytes();
            }
            ChunkVerdict::Accept(mut receipt) => {
                receipt.lrat_sha256 = lrat_sha;
                return LratVerdict::Accept(receipt);
            }
            ChunkVerdict::Reject { line, reason } => {
                let global_line = if line == 0 {
                    0
                } else {
                    idx * chunk_lines + line
                };
                return LratVerdict::Reject {
                    line: global_line,
                    reason,
                };
            }
        }
    }
    LratVerdict::Reject {
        line: 0,
        reason: "chunked LRAT verification terminated without finish verdict".to_string(),
    }
}

// ============================================================================
// Cube-and-Conquer Cover Refutation (`verify-cubes`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CubesReceipt {
    pub base_clauses: usize,
    pub cubes_checked: usize,
    pub cover_empty_clause_id: u64,
    pub leaf_empty_clause_ids: Vec<u64>,
    pub base_cnf_sha256: [u8; 32],
    pub cubes_sha256: [u8; 32],
    pub cover_lrat_sha256: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CubesVerdict {
    Accept(CubesReceipt),
    Reject { stage: String, reason: String },
}

/// Parse an iCNF / Cube-and-Conquer cubes file.
/// Accepts lines of the form `a <lit1> ... <litk> 0` or `<lit1> ... <litk> 0`.
pub fn parse_cubes(cubes_text: &str) -> Result<Vec<Vec<i64>>, String> {
    let mut cubes: Vec<Vec<i64>> = Vec::new();
    for (idx, raw_line) in cubes_text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') || line.starts_with('p') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        let start = if tokens[0] == "a" { 1 } else { 0 };
        if start >= tokens.len() {
            return Err(format!("line {}: empty cube specification", line_no));
        }
        let mut cube: Vec<i64> = Vec::new();
        let mut saw_zero = false;
        for &tok in &tokens[start..] {
            let lit: i64 = tok
                .parse()
                .map_err(|_| format!("line {}: invalid cube literal {}", line_no, tok))?;
            if lit == 0 {
                saw_zero = true;
                break;
            }
            cube.push(lit);
        }
        if !saw_zero || start + cube.len() + 1 != tokens.len() {
            return Err(format!(
                "line {}: cube missing terminating 0 or has trailing tokens",
                line_no
            ));
        }
        cubes.push(cube);
    }
    if cubes.is_empty() {
        return Err("cubes file contains no cubes".to_string());
    }
    Ok(cubes)
}

fn format_dimacs_cnf(nvars: usize, clauses: &[Vec<i64>]) -> Vec<u8> {
    use std::fmt::Write;
    let mut out = String::new();
    let _ = writeln!(&mut out, "p cnf {} {}", nvars, clauses.len());
    for cl in clauses {
        for &lit in cl {
            let _ = write!(&mut out, "{} ", lit);
        }
        let _ = writeln!(&mut out, "0");
    }
    out.into_bytes()
}

/// Verify a Cube-and-Conquer UNSAT decomposition:
/// 1. `(¬c_1) ∧ ... ∧ (¬c_m)` is refuted by `cover_lrat_bytes` (so `c_1 ∨ ... ∨ c_m` is a tautology),
/// 2. Each leaf `F ∧ c_i` (base clauses followed by unit clauses of `c_i`) is refuted by `leaf_lrats[i]`.
pub fn verify_cubes(
    base_cnf_bytes: &[u8],
    cubes_bytes: &[u8],
    cover_lrat_bytes: &[u8],
    leaf_lrats: &[Vec<u8>],
) -> CubesVerdict {
    let base_cnf_sha = sha256(base_cnf_bytes);
    let cubes_sha = sha256(cubes_bytes);
    let cover_lrat_sha = sha256(cover_lrat_bytes);

    let base_text = match std::str::from_utf8(base_cnf_bytes) {
        Ok(s) => s,
        Err(_) => {
            return CubesVerdict::Reject {
                stage: "base_cnf".to_string(),
                reason: "base CNF is not valid UTF-8".to_string(),
            }
        }
    };
    let (base_db, base_nvars, base_clauses) = match parse_dimacs_cnf(base_text) {
        Ok(v) => v,
        Err((line, reason)) => {
            return CubesVerdict::Reject {
                stage: "base_cnf".to_string(),
                reason: format!("line {}: {}", line, reason),
            }
        }
    };

    let cubes_text = match std::str::from_utf8(cubes_bytes) {
        Ok(s) => s,
        Err(_) => {
            return CubesVerdict::Reject {
                stage: "cubes".to_string(),
                reason: "cubes file is not valid UTF-8".to_string(),
            }
        }
    };
    let cubes = match parse_cubes(cubes_text) {
        Ok(c) => c,
        Err(reason) => {
            return CubesVerdict::Reject {
                stage: "cubes".to_string(),
                reason,
            }
        }
    };

    if leaf_lrats.len() != cubes.len() {
        return CubesVerdict::Reject {
            stage: "leaves".to_string(),
            reason: format!(
                "expected {} leaf LRAT proofs for {} cubes, got {}",
                cubes.len(),
                cubes.len(),
                leaf_lrats.len()
            ),
        };
    }

    let mut max_var = base_nvars;
    for cube in &cubes {
        for &lit in cube {
            let v = lit.unsigned_abs() as usize;
            if v > max_var {
                max_var = v;
            }
        }
    }

    // 1. Verify cover tautology: (¬c_1) ∧ ... ∧ (¬c_m) is UNSAT via cover_lrat.
    let cover_clauses: Vec<Vec<i64>> = cubes
        .iter()
        .map(|cube| cube.iter().map(|&lit| -lit).collect())
        .collect();
    let cover_cnf_bytes = format_dimacs_cnf(max_var, &cover_clauses);
    let cover_empty_clause_id = match verify_lrat(&cover_cnf_bytes, cover_lrat_bytes) {
        LratVerdict::Accept(r) => r.empty_clause_id,
        LratVerdict::Reject { line, reason } => {
            return CubesVerdict::Reject {
                stage: "cover".to_string(),
                reason: format!("cover LRAT rejected at line {}: {}", line, reason),
            }
        }
    };

    // 2. Verify each leaf F ∧ c_i is UNSAT via leaf_lrats[i].
    let base_clause_list: Vec<Vec<i64>> = base_db.values().cloned().collect();
    let mut leaf_empty_clause_ids: Vec<u64> = Vec::with_capacity(cubes.len());
    for (idx, (cube, leaf_lrat)) in cubes.iter().zip(leaf_lrats.iter()).enumerate() {
        let mut leaf_clauses = Vec::with_capacity(base_clause_list.len() + cube.len());
        leaf_clauses.extend(base_clause_list.iter().cloned());
        for &lit in cube {
            leaf_clauses.push(vec![lit]);
        }
        let leaf_cnf_bytes = format_dimacs_cnf(max_var, &leaf_clauses);
        match verify_lrat(&leaf_cnf_bytes, leaf_lrat) {
            LratVerdict::Accept(r) => leaf_empty_clause_ids.push(r.empty_clause_id),
            LratVerdict::Reject { line, reason } => {
                return CubesVerdict::Reject {
                    stage: format!("leaf_{}", idx + 1),
                    reason: format!("leaf {} LRAT rejected at line {}: {}", idx + 1, line, reason),
                }
            }
        }
    }

    CubesVerdict::Accept(CubesReceipt {
        base_clauses,
        cubes_checked: cubes.len(),
        cover_empty_clause_id,
        leaf_empty_clause_ids,
        base_cnf_sha256: base_cnf_sha,
        cubes_sha256: cubes_sha,
        cover_lrat_sha256: cover_lrat_sha,
    })
}

// ============================================================================
// Certified Propositional Model Counting (`verify-count`)
// ============================================================================

/// Exact arbitrary-precision unsigned integer (base 10^9 limbs, zero external crates).
#[derive(Debug, Clone, PartialEq, Eq)]
struct BigUint {
    limbs: Vec<u32>,
}

impl BigUint {
    const BASE: u64 = 1_000_000_000;

    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn one() -> Self {
        Self { limbs: vec![1] }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push((s % Self::BASE) as u32);
            carry = s / Self::BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Self { limbs: out }
    }

    fn mul(&self, other: &Self) -> Self {
        if self.limbs.is_empty() || other.limbs.is_empty() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &b) in other.limbs.iter().enumerate() {
                let prod = (a as u64) * (b as u64) + (out[i + j] as u64) + carry;
                out[i + j] = (prod % Self::BASE) as u32;
                carry = prod / Self::BASE;
            }
            out[i + other.limbs.len()] = carry as u32;
        }
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    fn shl_pow2(&self, k: usize) -> Self {
        let mut res = self.clone();
        for _ in 0..k {
            res = res.add(&res);
        }
        res
    }

    fn to_decimal(&self) -> String {
        if self.limbs.is_empty() {
            return "0".to_string();
        }
        use std::fmt::Write;
        let mut s = String::new();
        let last = self.limbs.len() - 1;
        let _ = write!(&mut s, "{}", self.limbs[last]);
        for i in (0..last).rev() {
            let _ = write!(&mut s, "{:09}", self.limbs[i]);
        }
        s
    }
}

#[derive(Debug, Clone)]
enum DagNode {
    True,
    False,
    Lit(i64),
    And(Vec<u64>),
    DecOr { var: usize, pos: u64, neg: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountReceipt {
    pub num_vars: usize,
    pub formula_clauses: usize,
    pub dag_nodes: usize,
    pub root_id: u64,
    pub model_count: String,
    pub equiv_method: String,
    pub cnf_sha256: [u8; 32],
    pub dag_sha256: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CountVerdict {
    Accept(CountReceipt),
    Reject { line: usize, reason: String },
}

fn eval_cnf_mask(clauses: &[Vec<i64>], mask: u64) -> bool {
    for cl in clauses {
        let mut sat = false;
        for &lit in cl {
            let v = (lit.unsigned_abs() as usize) - 1;
            let bit = ((mask >> v) & 1) == 1;
            if (lit > 0 && bit) || (lit < 0 && !bit) {
                sat = true;
                break;
            }
        }
        if !sat {
            return false;
        }
    }
    true
}

fn eval_dag_mask(order: &[(u64, DagNode)], root_id: u64, mask: u64) -> bool {
    let mut vals: BTreeMap<u64, bool> = BTreeMap::new();
    for (id, node) in order {
        let v = match node {
            DagNode::True => true,
            DagNode::False => false,
            DagNode::Lit(lit) => {
                let var = (lit.unsigned_abs() as usize) - 1;
                let bit = ((mask >> var) & 1) == 1;
                if *lit > 0 { bit } else { !bit }
            }
            DagNode::And(children) => children.iter().all(|c| vals[c]),
            DagNode::DecOr { var, pos, neg } => {
                let bit = ((mask >> (*var - 1)) & 1) == 1;
                if bit { vals[pos] } else { vals[neg] }
            }
        };
        vals.insert(*id, v);
    }
    vals[&root_id]
}

fn build_tseitin_dag_clauses(
    nvars: usize,
    order: &[(u64, DagNode)],
) -> (Vec<Vec<i64>>, BTreeMap<u64, i64>, usize) {
    let mut next_var = (nvars as i64) + 1;
    let mut id_to_var: BTreeMap<u64, i64> = BTreeMap::new();
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for (id, node) in order {
        let g = next_var;
        next_var += 1;
        id_to_var.insert(*id, g);
        match node {
            DagNode::True => {
                clauses.push(vec![g]);
            }
            DagNode::False => {
                clauses.push(vec![-g]);
            }
            DagNode::Lit(lit) => {
                clauses.push(vec![-g, *lit]);
                clauses.push(vec![g, -(*lit)]);
            }
            DagNode::And(children) => {
                // g -> c_i  for all i;  (∧ c_i) -> g
                let mut back = Vec::with_capacity(children.len() + 1);
                for c in children {
                    let cv = id_to_var[c];
                    clauses.push(vec![-g, cv]);
                    back.push(-cv);
                }
                back.push(g);
                clauses.push(back);
            }
            DagNode::DecOr { var, pos, neg } => {
                let x = *var as i64;
                let p = id_to_var[pos];
                let n = id_to_var[neg];
                // g <-> ((x ∧ p) ∨ (¬x ∧ n))
                // x -> (g <-> p): (-x, -g, p) and (-x, g, -p)
                // ¬x -> (g <-> n): (x, -g, n) and (x, g, -n)
                clauses.push(vec![-x, -g, p]);
                clauses.push(vec![-x, g, -p]);
                clauses.push(vec![x, -g, n]);
                clauses.push(vec![x, g, -n]);
            }
        }
    }
    (clauses, id_to_var, (next_var - 1) as usize)
}

/// Verify a deterministic d-DNNF / CPOG decision-DAG model count against a DIMACS CNF.
///
/// Checks:
/// 1. Acyclic topological DAG structure, decomposable AND nodes (pairwise disjoint
///    variable scopes), and deterministic decision-OR nodes (`x ∉ vars(pos) ∪ vars(neg)`).
/// 2. Forward & reverse semantic equivalence with the CNF:
///    - If `fwd_lrat` and `rev_lrat` are provided, verifies Tseitin-LRAT refutations of
///      `CNF ∧ ¬DAG` and `DAG ∧ ¬CNF`.
///    - Otherwise, for `nvars <= 16`, verifies exact truth-table equivalence over all
///      `2^nvars` assignments (failing closed with a counterexample if any mismatch).
///    - For `nvars > 16` without LRAT equivalence certificates, fails closed.
/// 3. Computes the exact arbitrary-precision model count.
pub fn verify_count(
    cnf_bytes: &[u8],
    dag_bytes: &[u8],
    fwd_lrat: Option<&[u8]>,
    rev_lrat: Option<&[u8]>,
) -> CountVerdict {
    let cnf_sha = sha256(cnf_bytes);
    let dag_sha = sha256(dag_bytes);

    let cnf_text = match std::str::from_utf8(cnf_bytes) {
        Ok(s) => s,
        Err(_) => {
            return CountVerdict::Reject {
                line: 0,
                reason: "CNF input is not valid UTF-8".to_string(),
            }
        }
    };
    let (cnf_db, nvars, formula_clauses) = match parse_dimacs_cnf(cnf_text) {
        Ok(v) => v,
        Err((line, reason)) => return CountVerdict::Reject { line, reason },
    };
    for (&cid, cl) in &cnf_db {
        for &lit in cl {
            let v = lit.unsigned_abs() as usize;
            if v == 0 || v > nvars {
                return CountVerdict::Reject {
                    line: 0,
                    reason: format!(
                        "CNF clause {} has literal {} outside 1..={}",
                        cid, lit, nvars
                    ),
                };
            }
        }
    }

    let dag_text = match std::str::from_utf8(dag_bytes) {
        Ok(s) => s,
        Err(_) => {
            return CountVerdict::Reject {
                line: 0,
                reason: "d-DNNF/CPOG input is not valid UTF-8".to_string(),
            }
        }
    };

    let mut header: Option<(usize, u64)> = None;
    let mut order: Vec<(u64, DagNode)> = Vec::new();
    let mut node_vars: BTreeMap<u64, BTreeSet<usize>> = BTreeMap::new();
    let mut node_counts: BTreeMap<u64, BigUint> = BTreeMap::new();

    for (idx, raw_line) in dag_text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens[0] == "p" {
            if header.is_some() {
                return CountVerdict::Reject {
                    line: line_no,
                    reason: "duplicate d-DNNF/CPOG header".to_string(),
                };
            }
            if tokens.len() != 4 || (tokens[1] != "ddnnf" && tokens[1] != "cpog") {
                return CountVerdict::Reject {
                    line: line_no,
                    reason: format!("malformed d-DNNF/CPOG header: {}", line),
                };
            }
            let dag_nvars: usize = match tokens[2].parse() {
                Ok(v) => v,
                Err(_) => {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: format!("invalid num_vars in header: {}", tokens[2]),
                    }
                }
            };
            let root_id: u64 = match tokens[3].parse() {
                Ok(v) if v > 0 => v,
                _ => {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: format!("invalid root_id in header: {}", tokens[3]),
                    }
                }
            };
            if dag_nvars != nvars {
                return CountVerdict::Reject {
                    line: line_no,
                    reason: format!(
                        "variable count mismatch: CNF has {}, DAG header has {}",
                        nvars, dag_nvars
                    ),
                };
            }
            header = Some((dag_nvars, root_id));
            continue;
        }

        if header.is_none() {
            return CountVerdict::Reject {
                line: line_no,
                reason: "DAG node appears before 'p ddnnf|cpog <nvars> <root_id>' header"
                    .to_string(),
            };
        }
        if tokens.len() < 2 {
            return CountVerdict::Reject {
                line: line_no,
                reason: "malformed DAG node line".to_string(),
            };
        }
        let id: u64 = match tokens[1].parse() {
            Ok(v) if v > 0 => v,
            _ => {
                return CountVerdict::Reject {
                    line: line_no,
                    reason: format!("invalid node id: {}", tokens[1]),
                }
            }
        };
        if node_vars.contains_key(&id) {
            return CountVerdict::Reject {
                line: line_no,
                reason: format!("duplicate node id {}", id),
            };
        }

        match tokens[0] {
            "t" => {
                if tokens.len() != 2 {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: "true node takes no extra arguments".to_string(),
                    };
                }
                node_vars.insert(id, BTreeSet::new());
                node_counts.insert(id, BigUint::one());
                order.push((id, DagNode::True));
            }
            "f" => {
                if tokens.len() != 2 {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: "false node takes no extra arguments".to_string(),
                    };
                }
                node_vars.insert(id, BTreeSet::new());
                node_counts.insert(id, BigUint::zero());
                order.push((id, DagNode::False));
            }
            "l" => {
                if tokens.len() != 3 {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: "literal node format: l <id> <lit>".to_string(),
                    };
                }
                let lit: i64 = match tokens[2].parse() {
                    Ok(v) if v != 0 => v,
                    _ => {
                        return CountVerdict::Reject {
                            line: line_no,
                            reason: format!("invalid literal: {}", tokens[2]),
                        }
                    }
                };
                let var = lit.unsigned_abs() as usize;
                if var > nvars {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: format!("literal {} exceeds num_vars {}", lit, nvars),
                    };
                }
                let mut vs = BTreeSet::new();
                vs.insert(var);
                node_vars.insert(id, vs);
                node_counts.insert(id, BigUint::one());
                order.push((id, DagNode::Lit(lit)));
            }
            "a" => {
                // Decomposable AND: `a <id> <c1> <c2> ... 0`
                let mut children: Vec<u64> = Vec::new();
                let mut saw_zero = false;
                for &tok in &tokens[2..] {
                    let cid: u64 = match tok.parse() {
                        Ok(v) => v,
                        Err(_) => {
                            return CountVerdict::Reject {
                                line: line_no,
                                reason: format!("invalid child id in AND node: {}", tok),
                            }
                        }
                    };
                    if cid == 0 {
                        saw_zero = true;
                        break;
                    }
                    if cid >= id || !node_vars.contains_key(&cid) {
                        return CountVerdict::Reject {
                            line: line_no,
                            reason: format!(
                                "AND node {} references undefined or non-topological child {}",
                                id, cid
                            ),
                        };
                    }
                    children.push(cid);
                }
                if !saw_zero || children.len() + 3 != tokens.len() {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: "AND node missing terminating 0 or trailing tokens".to_string(),
                    };
                }
                let mut union_vars: BTreeSet<usize> = BTreeSet::new();
                let mut prod = BigUint::one();
                for &cid in &children {
                    for &v in &node_vars[&cid] {
                        if !union_vars.insert(v) {
                            return CountVerdict::Reject {
                                line: line_no,
                                reason: format!(
                                    "AND node {} violates decomposability on variable {}",
                                    id, v
                                ),
                            };
                        }
                    }
                    prod = prod.mul(&node_counts[&cid]);
                }
                node_vars.insert(id, union_vars);
                node_counts.insert(id, prod);
                order.push((id, DagNode::And(children)));
            }
            "o" => {
                // Deterministic decision OR: `o <id> <dec_var> <pos_child> <neg_child>`
                if tokens.len() != 5 {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: "decision-OR node format: o <id> <dec_var> <pos> <neg>".to_string(),
                    };
                }
                let dec_var: usize = match tokens[2].parse() {
                    Ok(v) if v >= 1 && v <= nvars => v,
                    _ => {
                        return CountVerdict::Reject {
                            line: line_no,
                            reason: format!("invalid decision variable: {}", tokens[2]),
                        }
                    }
                };
                let pos: u64 = match tokens[3].parse() {
                    Ok(v) if v > 0 && v < id && node_vars.contains_key(&v) => v,
                    _ => {
                        return CountVerdict::Reject {
                            line: line_no,
                            reason: format!(
                                "decision-OR {} references invalid pos child {}",
                                id, tokens[3]
                            ),
                        }
                    }
                };
                let neg: u64 = match tokens[4].parse() {
                    Ok(v) if v > 0 && v < id && node_vars.contains_key(&v) => v,
                    _ => {
                        return CountVerdict::Reject {
                            line: line_no,
                            reason: format!(
                                "decision-OR {} references invalid neg child {}",
                                id, tokens[4]
                            ),
                        }
                    }
                };
                let pos_vars = &node_vars[&pos];
                let neg_vars = &node_vars[&neg];
                if pos_vars.contains(&dec_var) || neg_vars.contains(&dec_var) {
                    return CountVerdict::Reject {
                        line: line_no,
                        reason: format!(
                            "decision-OR {} violates disjointness: decision var {} occurs in child",
                            id, dec_var
                        ),
                    };
                }
                let mut union_children: BTreeSet<usize> = pos_vars.clone();
                for &v in neg_vars {
                    union_children.insert(v);
                }
                let pos_scaled = node_counts[&pos].shl_pow2(union_children.len() - pos_vars.len());
                let neg_scaled = node_counts[&neg].shl_pow2(union_children.len() - neg_vars.len());
                let total = pos_scaled.add(&neg_scaled);
                union_children.insert(dec_var);
                node_vars.insert(id, union_children);
                node_counts.insert(id, total);
                order.push((
                    id,
                    DagNode::DecOr {
                        var: dec_var,
                        pos,
                        neg,
                    },
                ));
            }
            other => {
                return CountVerdict::Reject {
                    line: line_no,
                    reason: format!("unknown DAG node tag: {}", other),
                }
            }
        }
    }

    let (_, root_id) = match header {
        Some(h) => h,
        None => {
            return CountVerdict::Reject {
                line: 1,
                reason: "missing 'p ddnnf|cpog <nvars> <root_id>' header".to_string(),
            }
        }
    };
    if !node_vars.contains_key(&root_id) {
        return CountVerdict::Reject {
            line: 0,
            reason: format!("root node {} not defined in DAG", root_id),
        };
    }

    let cnf_clauses: Vec<Vec<i64>> = cnf_db.values().cloned().collect();

    // Forward & reverse equivalence check.
    let equiv_method = match (fwd_lrat, rev_lrat) {
        (Some(fwd), Some(rev)) => {
            let (tseitin_clauses, id_to_var, max_t_var) = build_tseitin_dag_clauses(nvars, &order);
            let root_var = id_to_var[&root_id];

            // Forward: CNF ∧ Tseitin(DAG) ∧ (¬root_var) must be UNSAT.
            let mut fwd_clauses = cnf_clauses.clone();
            fwd_clauses.extend(tseitin_clauses.iter().cloned());
            fwd_clauses.push(vec![-root_var]);
            let fwd_cnf = format_dimacs_cnf(max_t_var, &fwd_clauses);
            if let LratVerdict::Reject { line, reason } = verify_lrat(&fwd_cnf, fwd) {
                return CountVerdict::Reject {
                    line,
                    reason: format!("forward equivalence LRAT rejected: {}", reason),
                };
            }

            // Reverse: Tseitin(DAG) ∧ root_var ∧ (¬CNF) must be UNSAT.
            // Encode ¬CNF as: for each clause C_i = (l_1 ∨ ... ∨ l_k), introduce aux var a_i
            // with (a_i -> ¬l_j) for all j, plus (a_1 ∨ ... ∨ a_m).
            let mut rev_clauses = tseitin_clauses;
            rev_clauses.push(vec![root_var]);
            let mut next_v = (max_t_var as i64) + 1;
            let mut any_falsified: Vec<i64> = Vec::with_capacity(cnf_clauses.len());
            for cl in &cnf_clauses {
                let av = next_v;
                next_v += 1;
                for &lit in cl {
                    rev_clauses.push(vec![-av, -lit]);
                }
                any_falsified.push(av);
            }
            rev_clauses.push(any_falsified);
            let rev_cnf = format_dimacs_cnf((next_v - 1) as usize, &rev_clauses);
            if let LratVerdict::Reject { line, reason } = verify_lrat(&rev_cnf, rev) {
                return CountVerdict::Reject {
                    line,
                    reason: format!("reverse equivalence LRAT rejected: {}", reason),
                };
            }
            "tseitin_lrat".to_string()
        }
        (Some(_), None) | (None, Some(_)) => {
            return CountVerdict::Reject {
                line: 0,
                reason: "both --fwd-lrat and --rev-lrat must be supplied together".to_string(),
            }
        }
        (None, None) => {
            if nvars > 16 {
                return CountVerdict::Reject {
                    line: 0,
                    reason: format!(
                        "nvars={} exceeds exhaustive equivalence limit (16); supply --fwd-lrat and --rev-lrat",
                        nvars
                    ),
                };
            }
            let total_assigns: u64 = 1u64 << nvars;
            for mask in 0..total_assigns {
                let cnf_val = eval_cnf_mask(&cnf_clauses, mask);
                let dag_val = eval_dag_mask(&order, root_id, mask);
                if cnf_val != dag_val {
                    let dir = if cnf_val { "forward (CNF => DAG)" } else { "reverse (DAG => CNF)" };
                    return CountVerdict::Reject {
                        line: 0,
                        reason: format!(
                            "{} equivalence failed at assignment mask 0x{:x} (cnf={}, dag={})",
                            dir, mask, cnf_val, dag_val
                        ),
                    };
                }
            }
            "exhaustive_exact".to_string()
        }
    };

    let root_vars_len = node_vars[&root_id].len();
    let total_models = node_counts[&root_id].shl_pow2(nvars - root_vars_len);

    CountVerdict::Accept(CountReceipt {
        num_vars: nvars,
        formula_clauses,
        dag_nodes: order.len(),
        root_id,
        model_count: total_models.to_decimal(),
        equiv_method,
        cnf_sha256: cnf_sha,
        dag_sha256: dag_sha,
    })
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
            LratVerdict::Reject { line, reason } => {
                panic!("unexpected reject at {}: {}", line, reason)
            }
        }
    }

    #[test]
    fn accepts_valid_rat_and_deletion() {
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
            LratVerdict::Reject { line, reason } => {
                panic!("unexpected reject at {}: {}", line, reason)
            }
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
        let lrat = "\
5 1 0 1 3 0
6 0 5 3 4 0
";
        assert!(matches!(
            verify_lrat(cnf.as_bytes(), lrat.as_bytes()),
            LratVerdict::Reject { .. }
        ));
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
        assert!(matches!(
            verify_lrat(cnf.as_bytes(), lrat.as_bytes()),
            LratVerdict::Reject { .. }
        ));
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
        assert!(matches!(
            verify_lrat(cnf.as_bytes(), lrat.as_bytes()),
            LratVerdict::Reject { .. }
        ));
    }

    // ---- Upgrade 5: Chunked LRAT + Snapshot Chaining + Boundary Compaction ----

    #[test]
    fn chunked_lrat_start_mid_finish_and_compaction() {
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
        let c1 = "11 -1 -2 0 1 7 10 0\n12 -1 2 0 2 6 10 0\n";
        let c2 = "13 -1 0 11 12 0\n13 d 1 2 6 7 10 11 12 0\n14 -2 0 13 3 5 9 0\n";
        let c3 = "15 0 13 14 4 8 9 0\n";

        let s1 = match verify_lrat_chunk(ChunkMode::Start, Some(cnf.as_bytes()), None, c1.as_bytes())
        {
            ChunkVerdict::Snapshot(s) => s,
            other => panic!("expected snapshot 1, got {:?}", other),
        };
        assert_eq!(s1.chunk_index, 1);
        assert_eq!(s1.compactions, 1);
        assert_eq!(s1.live_clauses.len(), 12);

        let s1_bytes = s1.to_bytes();
        let s2 = match verify_lrat_chunk(
            ChunkMode::Mid,
            Some(cnf.as_bytes()),
            Some(&s1_bytes),
            c2.as_bytes(),
        ) {
            ChunkVerdict::Snapshot(s) => s,
            other => panic!("expected snapshot 2, got {:?}", other),
        };
        assert_eq!(s2.chunk_index, 2);
        assert_eq!(s2.compactions, 2);
        assert_eq!(s2.deletions_applied, 7);
        // 12 + 2 added - 7 deleted = 7 live clauses after boundary compaction!
        assert_eq!(s2.live_clauses.len(), 7);
        assert!(!s2.live_clauses.contains_key(&1));

        let s2_bytes = s2.to_bytes();
        match verify_lrat_chunk(
            ChunkMode::Finish,
            Some(cnf.as_bytes()),
            Some(&s2_bytes),
            c3.as_bytes(),
        ) {
            ChunkVerdict::Accept(r) => {
                assert_eq!(r.empty_clause_id, 15);
                assert_eq!(r.clauses_added, 5);
                assert_eq!(r.deletions_applied, 7);
            }
            other => panic!("expected Accept on finish chunk, got {:?}", other),
        }

        // Also test automatic streaming multi-chunk helper with --chunk-lines 2
        let full_lrat = format!("{}{}{}", c1, c2, c3);
        match verify_lrat_chunked(cnf.as_bytes(), full_lrat.as_bytes(), 2) {
            LratVerdict::Accept(r) => {
                assert_eq!(r.empty_clause_id, 15);
                assert_eq!(r.deletions_applied, 7);
            }
            LratVerdict::Reject { line, reason } => {
                panic!("chunked verify rejected at {}: {}", line, reason)
            }
        }
    }

    #[test]
    fn chunked_lrat_rejects_tampered_snapshot_hash() {
        let cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let c1 = "5 1 0 1 2 0\n";
        let c2 = "6 0 5 3 4 0\n";
        let s1 = match verify_lrat_chunk(ChunkMode::Start, Some(cnf.as_bytes()), None, c1.as_bytes())
        {
            ChunkVerdict::Snapshot(s) => s,
            other => panic!("expected snapshot, got {:?}", other),
        };
        let mut tampered = String::from_utf8(s1.to_bytes()).unwrap();
        // Flip a clause literal without updating state_sha256
        tampered = tampered.replace("5 1 0", "5 -1 0");
        assert!(matches!(
            verify_lrat_chunk(
                ChunkMode::Finish,
                Some(cnf.as_bytes()),
                Some(tampered.as_bytes()),
                c2.as_bytes()
            ),
            ChunkVerdict::Reject { .. }
        ));
    }

    #[test]
    fn chunked_lrat_rejects_deleted_clause_across_boundary() {
        let cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let c1 = "5 d 1 0\n";
        let c2 = "6 1 0 1 2 0\n7 0 6 3 4 0\n";
        let s1 = match verify_lrat_chunk(ChunkMode::Start, Some(cnf.as_bytes()), None, c1.as_bytes())
        {
            ChunkVerdict::Snapshot(s) => s,
            other => panic!("expected snapshot, got {:?}", other),
        };
        let s1_bytes = s1.to_bytes();
        assert!(matches!(
            verify_lrat_chunk(
                ChunkMode::Finish,
                Some(cnf.as_bytes()),
                Some(&s1_bytes),
                c2.as_bytes()
            ),
            ChunkVerdict::Reject { .. }
        ));
    }

    #[test]
    fn chunked_lrat_rejects_truncated_finish_without_empty_clause() {
        let cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let c1 = "5 1 0 1 2 0\n";
        let s1 = match verify_lrat_chunk(ChunkMode::Start, Some(cnf.as_bytes()), None, c1.as_bytes())
        {
            ChunkVerdict::Snapshot(s) => s,
            other => panic!("expected snapshot, got {:?}", other),
        };
        let s1_bytes = s1.to_bytes();
        assert!(matches!(
            verify_lrat_chunk(
                ChunkMode::Finish,
                Some(cnf.as_bytes()),
                Some(&s1_bytes),
                b""
            ),
            ChunkVerdict::Reject { .. }
        ));
    }

    // ---- Upgrade 5: Cube-and-Conquer Cover Refutation (`verify-cubes`) ----

    #[test]
    fn verify_cubes_accepts_valid_cover_and_leaves() {
        // Base UNSAT formula: (1 2), (1 -2), (-1 2), (-1 -2)
        // Cubes: c1 = (1), c2 = (-1)
        // Cover negation CNF: (-1), (1) -> refuted by `3 0 1 2 0`
        // Leaf 1 (F ∧ (1)): clause 5 is (1). Hints: 5 3 4 -> empty clause!
        // Leaf 2 (F ∧ (-1)): clause 5 is (-1). Hints: 5 1 2 -> empty clause!
        let base_cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let cubes = "a 1 0\na -1 0\n";
        let cover_lrat = "3 0 1 2 0\n";
        let leaf1 = b"6 0 5 3 4 0\n".to_vec();
        let leaf2 = b"6 0 5 1 2 0\n".to_vec();

        match verify_cubes(
            base_cnf.as_bytes(),
            cubes.as_bytes(),
            cover_lrat.as_bytes(),
            &[leaf1, leaf2],
        ) {
            CubesVerdict::Accept(r) => {
                assert_eq!(r.base_clauses, 4);
                assert_eq!(r.cubes_checked, 2);
                assert_eq!(r.cover_empty_clause_id, 3);
                assert_eq!(r.leaf_empty_clause_ids, vec![6, 6]);
            }
            CubesVerdict::Reject { stage, reason } => {
                panic!("unexpected reject at {}: {}", stage, reason)
            }
        }
    }

    #[test]
    fn verify_cubes_rejects_incomplete_cover() {
        let base_cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        // Missing cube (-1): cover negation is just (-1), which is SAT!
        let cubes = "a 1 0\n";
        let bogus_cover_lrat = "2 0 1 0\n";
        let leaf1 = b"6 0 5 3 4 0\n".to_vec();
        match verify_cubes(
            base_cnf.as_bytes(),
            cubes.as_bytes(),
            bogus_cover_lrat.as_bytes(),
            &[leaf1],
        ) {
            CubesVerdict::Reject { stage, .. } => assert_eq!(stage, "cover"),
            CubesVerdict::Accept(_) => panic!("must reject incomplete cube cover"),
        }
    }

    #[test]
    fn verify_cubes_rejects_bad_leaf() {
        let base_cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let cubes = "a 1 0\na -1 0\n";
        let cover_lrat = "3 0 1 2 0\n";
        let leaf1 = b"6 0 5 3 4 0\n".to_vec();
        let bad_leaf2 = b"6 0 5 3 4 0\n".to_vec(); // wrong hints for leaf 2
        match verify_cubes(
            base_cnf.as_bytes(),
            cubes.as_bytes(),
            cover_lrat.as_bytes(),
            &[leaf1, bad_leaf2],
        ) {
            CubesVerdict::Reject { stage, .. } => assert_eq!(stage, "leaf_2"),
            CubesVerdict::Accept(_) => panic!("must reject invalid leaf LRAT"),
        }
    }

    // ---- Upgrade 5: Certified Model Counting (`verify-count`) ----

    #[test]
    fn verify_count_accepts_exact_ddnnf_and_counts_models() {
        // Formula on 3 vars: (1 ∨ 2) ∧ (3)
        // Models of (1 ∨ 2) on {1,2}: (T,T), (T,F), (F,T) => 3 models.
        // Conjoined with (3): 3 * 1 = 3 models out of 8.
        // Decision-DNNF:
        //   1: t
        //   2: l 2
        //   3: o 1 1 2   (x1 ? True : x2) -> vars={1,2}, count = 1*2^1 + 1*2^0 = 3
        //   4: l 3       (x3)            -> vars={3}, count = 1
        //   5: a 3 4 0   (decomposable AND: {1,2} ∩ {3} = ∅) -> count = 3
        let cnf = "p cnf 3 2\n1 2 0\n3 0\n";
        let ddnnf = "\
p ddnnf 3 5
t 1
l 2 2
o 3 1 1 2
l 4 3
a 5 3 4 0
";
        match verify_count(cnf.as_bytes(), ddnnf.as_bytes(), None, None) {
            CountVerdict::Accept(r) => {
                assert_eq!(r.num_vars, 3);
                assert_eq!(r.model_count, "3");
                assert_eq!(r.equiv_method, "exhaustive_exact");
            }
            CountVerdict::Reject { line, reason } => {
                panic!("unexpected count reject at {}: {}", line, reason)
            }
        }
    }

    #[test]
    fn verify_count_scales_unused_variables() {
        // Formula on 4 vars with only (1 ∨ 2) -> 3 * 2^2 = 12 models.
        let cnf = "p cnf 4 1\n1 2 0\n";
        let ddnnf = "\
p ddnnf 4 3
t 1
l 2 2
o 3 1 1 2
";
        match verify_count(cnf.as_bytes(), ddnnf.as_bytes(), None, None) {
            CountVerdict::Accept(r) => assert_eq!(r.model_count, "12"),
            CountVerdict::Reject { line, reason } => {
                panic!("unexpected count reject at {}: {}", line, reason)
            }
        }
    }

    #[test]
    fn verify_count_rejects_non_decomposable_and() {
        // Both children mention variable 1 -> violates decomposability!
        let cnf = "p cnf 2 1\n1 0\n";
        let ddnnf = "\
p ddnnf 2 3
l 1 1
l 2 1
a 3 1 2 0
";
        assert!(matches!(
            verify_count(cnf.as_bytes(), ddnnf.as_bytes(), None, None),
            CountVerdict::Reject { .. }
        ));
    }

    #[test]
    fn verify_count_rejects_non_equivalent_dag() {
        // CNF is (1 ∧ 2) (1 model), DAG is (1 ∨ 2) (3 models) -> reverse equivalence fails!
        let cnf = "p cnf 2 2\n1 0\n2 0\n";
        let ddnnf = "\
p ddnnf 2 3
t 1
l 2 2
o 3 1 1 2
";
        assert!(matches!(
            verify_count(cnf.as_bytes(), ddnnf.as_bytes(), None, None),
            CountVerdict::Reject { .. }
        ));
    }

    #[test]
    fn verify_count_accepts_tseitin_lrat_equivalence() {
        // Formula on 1 var: (1)
        // DAG: node 1 = `l 1 1` -> Tseitin var 2 <-> var 1:
        //   Tseitin clauses: (-2 1), (2 -1)
        // Forward CNF (CNF ∧ Tseitin ∧ -root):
        //   1: (1)
        //   2: (-2 1)
        //   3: (2 -1)
        //   4: (-2)
        //   LRAT: `5 0 1 3 4 0`
        // Reverse CNF (Tseitin ∧ root ∧ ¬CNF):
        //   1: (-2 1)
        //   2: (2 -1)
        //   3: (2)
        //   4: (-3 -1)   (aux var 3 -> ¬lit 1)
        //   5: (3)       (at least one clause falsified)
        //   LRAT: `6 0 3 1 5 4 0`
        let cnf = "p cnf 1 1\n1 0\n";
        let ddnnf = "p ddnnf 1 1\nl 1 1\n";
        let fwd_lrat = "5 0 1 3 4 0\n";
        let rev_lrat = "6 0 3 1 5 4 0\n";
        match verify_count(
            cnf.as_bytes(),
            ddnnf.as_bytes(),
            Some(fwd_lrat.as_bytes()),
            Some(rev_lrat.as_bytes()),
        ) {
            CountVerdict::Accept(r) => {
                assert_eq!(r.model_count, "1");
                assert_eq!(r.equiv_method, "tseitin_lrat");
            }
            CountVerdict::Reject { line, reason } => {
                panic!("unexpected tseitin_lrat reject at {}: {}", line, reason)
            }
        }
    }
}
