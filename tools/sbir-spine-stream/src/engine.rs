use crate::{
    bad,
    disk::{Blob, Index, Stack, Table},
    json::{self, J},
    model::*,
    sha::{self, Digest},
    R,
};
use std::{io::Write, path::Path};

#[derive(Default)]
pub struct Stats {
    pub lines: u64,
    pub bytes: u64,
    pub decls: u64,
    pub exprs: u64,
    pub names: u64,
    pub levels: u64,
    pub merged: [u64; 2],
    pub rewrites: [u64; 4],
    pub out: [u64; 4],
    pub refs: u64,
    pub compactions: u64,
    pub reclaimed_nodes: u64,
}
pub struct Maps {
    tables: [Table<1>; 3],
    keys: [Table<1>; 3],
    counts: [u32; 3],
}
impl Maps {
    pub fn new(p: &Path, b: usize, s: &str) -> R<Self> {
        Ok(Self {
            tables: [
                Table::new(p, &format!("{s}n"), b)?,
                Table::new(p, &format!("{s}l"), b)?,
                Table::new(p, &format!("{s}e"), b)?,
            ],
            keys: [
                Table::new(p, &format!("{s}nk"), b)?,
                Table::new(p, &format!("{s}lk"), b)?,
                Table::new(p, &format!("{s}ek"), b)?,
            ],
            counts: [0; 3],
        })
    }
    fn get(&mut self, f: usize, id: u32) -> R<u32> {
        if id == 0 && f != 2 {
            return Ok(0);
        }
        let [v] = self.tables[f].get(id)?;
        if v == 0 {
            Err(bad(format!("undefined namespace {f} ID {id}")))
        } else {
            Ok(v)
        }
    }
    fn set(&mut self, f: usize, id: u32, v: u32) -> R<()> {
        if (id == 0 && f != 2) || self.tables[f].get(id)?[0] != 0 {
            return Err(bad(format!("duplicate or reserved ID {id}")));
        }
        let idx = self.counts[f];
        self.counts[f] = idx
            .checked_add(1)
            .ok_or_else(|| bad("input ID map overflow"))?;
        self.keys[f].set(idx, [id])?;
        self.tables[f].set(id, [v])
    }
    fn for_each_value(&mut self, mut visit: impl FnMut(u32) -> R<()>) -> R<()> {
        for f in 0..3 {
            for idx in 0..self.counts[f] {
                let [id] = self.keys[f].get(idx)?;
                let [v] = self.tables[f].get(id)?;
                if v != 0 {
                    visit(v)?;
                }
            }
        }
        Ok(())
    }
    fn remap_values(&mut self, mut remap: impl FnMut(u32) -> R<u32>) -> R<()> {
        for f in 0..3 {
            for idx in 0..self.counts[f] {
                let [id] = self.keys[f].get(idx)?;
                let [v] = self.tables[f].get(id)?;
                if v != 0 {
                    let nv = remap(v)?;
                    self.tables[f].set(id, [nv])?;
                }
            }
        }
        Ok(())
    }
}
struct Window {
    slots: Vec<(Node, u32)>,
}
impl Window {
    fn new(bytes: usize) -> Self {
        Self {
            slots: vec![([0; 4], 0); (bytes / 20).max(1)],
        }
    }
    fn slot(&self, n: Node) -> usize {
        let mut h = 0x811c9dc5u32;
        for v in n {
            h = (h ^ v).wrapping_mul(0x01000193);
            h ^= h >> 16
        }
        h as usize % self.slots.len()
    }
}
pub struct Engine {
    nodes: Table<4>,
    next: u32,
    blob: Blob,
    window: Window,
    signatures: Table<9>,
    names: Index,
    decls: Index,
    // Name-indexed owner declaration, canonical name, pin bit, constant use count.
    symbols: Table<4>,
    live: Table<1>,
    outid: Table<1>,
    stack: Stack,
    special: [u32; 3],
    basis: Vec<u32>,
    pin_ops: [u32; 8],
    pin_names: Vec<(u32, u8)>,
    pub stats: Stats,
    pub header: Vec<u8>,
    pub tokens: usize,
}
impl Engine {
    pub fn new(p: &Path, b: usize, tokens: usize) -> R<Self> {
        let mut e = Self {
            nodes: Table::new(p, "nodes", b * 6)?,
            next: 1,
            blob: Blob::new(&p.join("payload"))?,
            window: Window::new(b * 2),
            signatures: Table::new(p, "sha256", b * 7)?,
            names: Index::new(p, "names", b)?,
            decls: Index::new(p, "decls", b)?,
            symbols: Table::new(p, "symbols", b * 2)?,
            live: Table::new(p, "live", b * 2)?,
            outid: Table::new(p, "out", b * 2)?,
            stack: Stack::new(p, b)?,
            special: [0; 3],
            basis: vec![],
            pin_ops: [0; 8],
            pin_names: vec![],
            stats: Stats::default(),
            header: vec![],
            tokens,
        };
        for (i, s) in ["Eq.refl", "Eq.symm", "Eq.trans"].iter().enumerate() {
            e.special[i] = e.path(s)?
        }
        // Kernel reductions and literal elaboration can consult these by
        // built-in name without an explicit Const edge in the expression DAG.
        for s in [
            "Nat",
            "Bool",
            "String",
            "Char",
            "List",
            "UInt8",
            "UInt32",
            "ByteArray",
            "Array",
            "Quot",
            "Quot.mk",
            "Quot.lift",
            "Quot.ind",
            "Eq",
        ] {
            let id = e.path(s)?;
            e.basis.push(id)
        }
        // The stock verifier itself refers to constants in embedded Nat
        // certificates. Such incoming edges are absent from the export.
        for (i, op) in [
            "Nat.div",
            "Nat.mod",
            "Nat.gcd",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
            "Nat.shiftLeft",
            "Nat.shiftRight",
        ]
        .iter()
        .enumerate()
        {
            e.pin_ops[i] = e.path(op)?;
        }
        for line in include_str!("nat_pin_names.tsv").lines() {
            let (mask, name) = line
                .split_once('\t')
                .ok_or_else(|| bad("invalid pin name table"))?;
            let n = e.path(name)?;
            let mut symbol = e.symbols.get(n)?;
            symbol[2] |= 2;
            e.symbols.set(n, symbol)?;
            e.pin_names.push((n, mask.parse().map_err(bad)?));
        }
        Ok(e)
    }
    fn add(&mut self, n: Node) -> R<u32> {
        let id = self.next;
        self.next = id
            .checked_add(1)
            .ok_or_else(|| bad("four-billion-row internal format limit"))?;
        self.nodes.set(id, n)?;
        Ok(id)
    }
    fn intern(&mut self, n: Node) -> R<u32> {
        let i = self.window.slot(n);
        let (old, id) = self.window.slots[i];
        if old == n && id != 0 {
            return Ok(id);
        }
        let id = self.add(n)?;
        self.window.slots[i] = (n, id);
        Ok(id)
    }
    fn stored(&mut self, k: u32, a: u32, bytes: &[u8]) -> R<u32> {
        let (lo, hi) = self.blob.put(bytes)?;
        self.add([k, a, lo, hi])
    }
    fn name(&mut self, k: u32, pre: u32, body: &[u8]) -> R<u32> {
        let mut bytes = vec![k as u8];
        sha::extend(&mut bytes, self.cached(pre)?.1);
        bytes.extend_from_slice(body);
        let h = sha::hash(&bytes);
        if let Some(id) = self.names.find(&h)? {
            return Ok(id);
        }
        let id = if k == NS {
            self.stored(NS, pre, body)?
        } else {
            let n = u64::from_le_bytes(body.try_into().unwrap());
            self.add([NN, pre, n as u32, (n >> 32) as u32])?
        };
        self.save(id, u32::MAX, h)?;
        self.names.insert(h, id)?;
        Ok(id)
    }
    pub fn path(&mut self, s: &str) -> R<u32> {
        let mut n = 0;
        for part in s.split('.') {
            if part.is_empty() {
                return Err(bad("empty name component"));
            }
            n = if let Ok(v) = part.parse::<u64>() {
                self.name(NN, n, &v.to_le_bytes())?
            } else {
                self.name(NS, n, part.as_bytes())?
            }
        }
        Ok(n)
    }
    pub fn pin(&mut self, id: u32) -> R<()> {
        let mut s = self.symbols.get(id)?;
        s[2] |= 1;
        self.symbols.set(id, s)
    }
    fn save(&mut self, id: u32, scope: u32, h: Digest) -> R<()> {
        let mut v = [0; 9];
        v[0] = scope;
        v[1..].copy_from_slice(&h);
        self.signatures.set(id, v)
    }
    fn cached(&mut self, id: u32) -> R<(u32, Digest)> {
        if id == 0 {
            return Ok((u32::MAX, [0; 8]));
        }
        let v = self.signatures.get(id)?;
        Ok((v[0], v[1..].try_into().unwrap()))
    }
    /// Postorder Merkle hashing with positional universe parameters and de
    /// Bruijn binders. A disk stack also handles arbitrarily deep app spines.
    fn digest(&mut self, root: u32, scope: u32, params: &[u32]) -> R<Digest> {
        self.stack.push([root, 0])?;
        let mut bytes = Vec::with_capacity(112);
        while let Some([id, post]) = self.stack.pop()? {
            let (old, _) = self.cached(id)?;
            if old == u32::MAX || old == scope {
                continue;
            }
            let n = self.nodes.get(id)?;
            let k = n[0];
            let count = if k == PARAM { 0 } else { arity(k) };
            if post == 0 && count != 0 {
                self.stack.push([id, 1])?;
                for &child in &n[1..1 + count] {
                    self.stack.push([child, 0])?
                }
                continue;
            }
            bytes.clear();
            bytes.push(k as u8);
            let mut universal = true;
            for &child in &n[1..1 + count] {
                let (key, h) = self.cached(child)?;
                universal &= key == u32::MAX;
                sha::extend(&mut bytes, h)
            }
            match k {
                PARAM => {
                    let pos = params
                        .iter()
                        .position(|&p| p == n[1])
                        .ok_or_else(|| bad("undeclared universe parameter"))?;
                    bytes.extend_from_slice(&(pos as u32).to_le_bytes());
                    universal = false
                }
                NAT | STR => bytes.extend(self.blob.read(n[2], n[3])?),
                BVAR => bytes.extend(n[1].to_le_bytes()),
                PROJ => bytes.extend(n[3].to_le_bytes()),
                _ => (),
            }
            self.save(
                id,
                if universal { u32::MAX } else { scope },
                sha::hash(&bytes),
            )?
        }
        Ok(self.cached(root)?.1)
    }
    fn decl(&mut self, mut j: J, m: &mut Maps, pins: bool) -> R<()> {
        if pins {
            for n in members(&j)? {
                let id = m.get(0, n)?;
                self.pin(id)?
            }
            return Ok(());
        }
        refs(&mut j, &mut |expr, _, id| {
            m.get(if expr { 2 } else { 0 }, id)
        })?;
        let ids = members(&j)?;
        let (&first, _) = ids
            .split_first()
            .ok_or_else(|| bad("empty declaration block"))?;
        let (kind, v) = j.obj()?.first_key_value().unwrap();
        let mut alias = 0;
        if kind == "thm" || kind == "def" {
            let ps = v
                .field("levelParams")?
                .arr()?
                .iter()
                .map(J::nat)
                .collect::<R<Vec<_>>>()?;
            let mut ctx = 0;
            for &p in &ps {
                ctx = self.intern([LIST, p, ctx, 0])?
            }
            let scope = ctx.checked_add(1).ok_or_else(|| bad("scope overflow"))?;
            let mut bytes = vec![if kind == "thm" { 1 } else { 2 }];
            bytes.extend((ps.len() as u32).to_le_bytes());
            sha::extend(
                &mut bytes,
                self.digest(v.field("type")?.nat()?, scope, &ps)?,
            );
            if kind == "def" {
                sha::extend(
                    &mut bytes,
                    self.digest(v.field("value")?.nat()?, scope, &ps)?,
                );
                let mut safety = String::new();
                v.field("safety")?.render(&mut safety);
                bytes.extend(safety.bytes());
            }
            let h = sha::hash(&bytes);
            let single = v
                .obj()?
                .get("all")
                .map_or(Ok(true), |a| Ok::<_, std::io::Error>(a.arr()?.len() <= 1))?;
            if single {
                if let Some(canon) = self.decls.find(&h)? {
                    if self.symbols.get(first)?[2] == 0 {
                        alias = canon;
                        self.stats.merged[usize::from(kind == "def")] += 1
                    }
                } else {
                    self.decls.insert(h, first)?
                }
            }
        }
        let mut bytes = String::new();
        j.render(&mut bytes);
        let id = self.stored(DECL, first, bytes.as_bytes())?;
        for n in ids {
            let mut s = self.symbols.get(n)?;
            if s[0] != 0 {
                return Err(bad("duplicate declaration name"));
            }
            s[0] = id;
            s[1] = alias;
            self.symbols.set(n, s)?
        }
        self.stats.decls += 1;
        Ok(())
    }
    pub fn ingest(&mut self, j: J, m: &mut Maps, pins: bool) -> R<()> {
        let o = j.obj()?;
        if o.contains_key("meta") {
            if !pins {
                if !self.header.is_empty() {
                    return Err(bad("duplicate header"));
                }
                let mut s = String::new();
                j.render(&mut s);
                self.header = s.into_bytes()
            }
            return Ok(());
        }
        let ns = ["in", "il", "ie"].iter().position(|s| o.contains_key(*s));
        let Some(f) = ns else {
            if o.len() != 1
                || !o.keys().all(|s| {
                    matches!(
                        s.as_str(),
                        "inductive" | "quot" | "axiom" | "thm" | "def" | "opaque"
                    )
                })
            {
                return Err(bad("unknown declaration record"));
            }
            return self.decl(j, m, pins);
        };
        if pins && f != 0 {
            return Ok(());
        }
        let key = ["in", "il", "ie"][f];
        let id = j.field(key)?.nat()?;
        if o.len() != 2 {
            return Err(bad("mixed row kinds"));
        }
        let (tag, v) = o.iter().find(|(s, _)| s.as_str() != key).unwrap();
        let child = |m: &mut Maps, f, k: &str| m.get(f, v.field(k)?.nat()?);
        let n = match (f, tag.as_str()) {
            (0, "str" | "num") => {
                let pre = child(m, 0, "pre")?;
                let n = if tag == "str" {
                    self.name(NS, pre, v.field("str")?.string()?.as_bytes())?
                } else {
                    let J::Num(s) = v.field("i")? else {
                        return Err(bad("invalid name numeral"));
                    };
                    self.name(NN, pre, &s.parse::<u64>().map_err(bad)?.to_le_bytes())?
                };
                if !pins {
                    self.stats.names += 1
                }
                return m.set(f, id, n);
            }
            (1, "param") => [PARAM, m.get(0, v.nat()?)?, 0, 0],
            (1, "succ") => [SUCC, m.get(1, v.nat()?)?, 0, 0],
            (1, "max" | "imax") => {
                let [a, b] = v.arr()? else {
                    return Err(bad("expected two levels"));
                };
                [
                    if tag == "max" { MAX } else { IMAX },
                    m.get(1, a.nat()?)?,
                    m.get(1, b.nat()?)?,
                    0,
                ]
            }
            (2, "bvar") => [BVAR, v.nat()?, 0, 0],
            (2, "sort") => [SORT, m.get(1, v.nat()?)?, 0, 0],
            (2, "app") => [APP, child(m, 2, "fn")?, child(m, 2, "arg")?, 0],
            (2, "lam" | "forallE") => {
                child(m, 0, "name")?;
                [
                    if tag == "lam" { LAM } else { PI },
                    child(m, 2, "type")?,
                    child(m, 2, "body")?,
                    0,
                ]
            }
            (2, "letE") => {
                child(m, 0, "name")?;
                [
                    LET,
                    child(m, 2, "type")?,
                    child(m, 2, "value")?,
                    child(m, 2, "body")?,
                ]
            }
            (2, "proj") => [
                PROJ,
                child(m, 0, "typeName")?,
                child(m, 2, "struct")?,
                v.field("idx")?.nat()?,
            ],
            (2, "natVal" | "strVal") => {
                let b = v.string()?.as_bytes();
                let n = self.stored(if tag == "natVal" { NAT } else { STR }, 0, b)?;
                self.stats.exprs += 1;
                return m.set(f, id, n);
            }
            (2, "const") => {
                let name = child(m, 0, "name")?;
                let mut s = self.symbols.get(name)?;
                s[3] = s[3]
                    .checked_add(1)
                    .ok_or_else(|| bad("constant use count overflow"))?;
                self.stats.refs += 1;
                self.symbols.set(name, s)?;
                let mut list = 0;
                for l in v.field("us")?.arr()?.iter().rev() {
                    let a = m.get(1, l.nat()?)?;
                    list = self.intern([LIST, a, list, 0])?
                }
                [CONST, if s[1] == 0 { name } else { s[1] }, list, 0]
            }
            _ => return Err(bad(format!("unknown {key} row {tag}"))),
        };
        let node = if let Some((x, k)) = self.reduce(n)? {
            self.stats.rewrites[k] += 1;
            x
        } else {
            self.intern(n)?
        };
        m.set(f, id, node)?;
        if f == 2 {
            self.stats.exprs += 1
        } else {
            self.stats.levels += 1
        }
        Ok(())
    }
    fn binder(&mut self, body: u32, arg: u32) -> R<Option<u32>> {
        let n = self.nodes.get(body)?;
        Ok(match n {
            [BVAR, 0, _, _] => Some(arg),
            [BVAR, i, _, _] => Some(self.intern([BVAR, i - 1, 0, 0])?),
            [CONST | SORT | NAT | STR, _, _, _] => Some(body),
            _ => None,
        })
    }
    fn apps(&mut self, mut id: u32, args: &mut [u32]) -> R<u32> {
        for a in args.iter_mut().rev() {
            let n = self.nodes.get(id)?;
            if n[0] != APP {
                return Ok(0);
            }
            *a = n[2];
            id = n[1]
        }
        let n = self.nodes.get(id)?;
        Ok(if n[0] == CONST { n[1] } else { 0 })
    }
    fn reduce(&mut self, n: Node) -> R<Option<(u32, usize)>> {
        if n[0] == LET {
            return Ok(self.binder(n[3], n[2])?.map(|v| (v, 3)));
        }
        if n[0] != APP {
            return Ok(None);
        }
        let f = self.nodes.get(n[1])?;
        if f[0] == LAM {
            return Ok(self.binder(f[2], n[2])?.map(|v| (v, 2)));
        }
        if f[0] != APP {
            return Ok(None);
        }
        let mut a = [0; 3];
        let head = self.apps(n[1], &mut a)?;
        if head == self.special[1] {
            let mut inner = [0; 4];
            if self.apps(n[2], &mut inner)? == head {
                return Ok(Some((inner[3], 0)));
            }
            if self.apps(n[2], &mut [0; 2])? == self.special[0] {
                return Ok(Some((n[2], 0)));
            }
        }
        let mut a = [0; 5];
        if self.apps(n[1], &mut a)? == self.special[2] {
            if self.apps(a[4], &mut [0; 2])? == self.special[0] {
                return Ok(Some((n[2], 1)));
            }
            if self.apps(n[2], &mut [0; 2])? == self.special[0] {
                return Ok(Some((a[4], 1)));
            }
        }
        Ok(None)
    }
    fn decl_json(&mut self, n: Node) -> R<J> {
        json::parse(&self.blob.read(n[2], n[3])?, self.tokens)
    }
    fn alias(&mut self, n: u32) -> R<u32> {
        let s = self.symbols.get(n)?;
        Ok(if s[1] == 0 { n } else { s[1] })
    }
    // Rows are topological except for name-to-declaration edges. A reverse
    // sweep handles older dependencies sequentially. Only a forward edge
    // discovered after its target was swept needs the disk worklist.
    fn enqueue(&mut self, id: u32, cursor: u32) -> R<()> {
        if id != 0 && self.live.get(id)?[0] == 0 {
            self.live.set(id, [1])?;
            if id > cursor {
                self.stack.push([id, 0])?;
            }
        }
        Ok(())
    }
    fn owner(&mut self, name: u32, cursor: u32) -> R<()> {
        let name = self.alias(name)?;
        let s = self.symbols.get(name)?;
        self.enqueue(s[0], cursor)
    }
    fn trace(&mut self, id: u32, cursor: u32) -> R<()> {
        let n = self.nodes.get(id)?;
        if n[0] == DECL {
            if let Some(op) = self.pin_ops.iter().position(|name| *name == n[1]) {
                for i in 0..self.pin_names.len() {
                    let (name, mask) = self.pin_names[i];
                    if mask & (1 << op) != 0 {
                        let owner = self.symbols.get(name)?[0];
                        if owner < id {
                            self.enqueue(owner, cursor)?;
                        }
                    }
                }
            }
            let mut j = self.decl_json(n)?;
            refs(&mut j, &mut |_, key, r| {
                if matches!(key, "all" | "induct" | "ctor" | "ctors") {
                    self.owner(r, cursor)?;
                }
                self.enqueue(r, cursor)?;
                Ok(r)
            })?;
        } else {
            if matches!(n[0], CONST | PROJ) {
                self.owner(n[1], cursor)?;
            }
            if n[0] == NAT {
                self.owner(self.basis[0], cursor)?;
            }
            if n[0] == STR {
                for i in 0..self.basis.len() {
                    self.owner(self.basis[i], cursor)?;
                }
            }
            for &r in &n[1..1 + arity(n[0])] {
                self.enqueue(r, cursor)?;
            }
        }
        Ok(())
    }
    pub fn mark(&mut self, rooted: bool) -> R<()> {
        if self.header.is_empty() {
            return Err(bad("missing export header"));
        }
        for id in 1..self.next {
            let n = self.nodes.get(id)?;
            if matches!(n[0], NS | NN) {
                let s = self.symbols.get(id)?;
                if s[2] & 1 != 0 {
                    if s[0] == 0 {
                        return Err(bad(format!("required name missing (name row {id})")));
                    }
                    self.enqueue(s[0], u32::MAX)?;
                }
            }
            if n[0] == DECL && !rooted && self.symbols.get(n[1])?[1] == 0 {
                self.enqueue(id, u32::MAX)?;
            }
        }
        for id in (1..self.next).rev() {
            if self.live.get(id)?[0] != 0 {
                self.trace(id, id)?;
            }
        }
        while let Some([id, _]) = self.stack.pop()? {
            self.trace(id, 0)?;
        }
        Ok(())
    }
    /// Chunk-boundary dead-node compaction pass: marks all nodes reachable from
    /// active input-ID maps, names, and non-aliased/pinned declarations, then
    /// compacts `nodes`, `signatures`, `symbols`, and all index references into
    /// a dense, order-preserving `1..new_next` table so output is byte-identical.
    pub fn compact_boundary(&mut self, m: &mut Maps) -> R<u32> {
        let old_next = self.next;
        if old_next <= 1 {
            self.stats.compactions += 1;
            return Ok(0);
        }
        for id in 1..old_next {
            self.live.set(id, [0])?;
        }
        for id in 1..old_next {
            let n = self.nodes.get(id)?;
            if matches!(n[0], NS | NN) {
                self.enqueue(id, u32::MAX)?;
            } else if n[0] == DECL {
                let s = self.symbols.get(n[1])?;
                if s[1] == 0 || (s[2] & 1) != 0 {
                    self.enqueue(id, u32::MAX)?;
                }
            }
        }
        m.for_each_value(|v| self.enqueue(v, u32::MAX))?;

        for id in (1..old_next).rev() {
            if self.live.get(id)?[0] != 0 {
                self.trace(id, id)?;
            }
        }
        while let Some([id, _]) = self.stack.pop()? {
            self.trace(id, 0)?;
        }

        let mut new_next = 1u32;
        for id in 1..old_next {
            if self.live.get(id)?[0] != 0 {
                self.outid.set(id, [new_next])?;
                new_next += 1;
            } else {
                self.outid.set(id, [0])?;
            }
        }

        if new_next == old_next {
            for id in 1..old_next {
                self.live.set(id, [0])?;
                self.outid.set(id, [0])?;
            }
            self.stats.compactions += 1;
            return Ok(0);
        }

        let remap_id = |outid: &mut Table<1>, id: u32| -> R<u32> {
            if id == 0 {
                Ok(0)
            } else {
                Ok(outid.get(id)?[0])
            }
        };

        self.window.slots.fill(([0; 4], 0));
        for old_id in 1..old_next {
            let [new_id] = self.outid.get(old_id)?;
            if new_id == 0 {
                continue;
            }
            let mut n = self.nodes.get(old_id)?;
            let k = n[0];
            if k == DECL {
                n[1] = remap_id(&mut self.outid, n[1])?;
                let mut j = self.decl_json(n)?;
                refs(&mut j, &mut |_, _, r| remap_id(&mut self.outid, r))?;
                let mut body = String::new();
                j.render(&mut body);
                let (lo, hi) = self.blob.put(body.as_bytes())?;
                n[2] = lo;
                n[3] = hi;
            } else {
                for i in 1..=arity(k) {
                    n[i] = remap_id(&mut self.outid, n[i])?;
                }
            }
            self.nodes.set(new_id, n)?;

            let sig = self.signatures.get(old_id)?;
            if sig[0] == u32::MAX {
                self.signatures.set(new_id, sig)?;
            } else {
                self.signatures.set(new_id, [0; 9])?;
            }

            if matches!(k, NS | NN) {
                let mut s = self.symbols.get(old_id)?;
                s[0] = remap_id(&mut self.outid, s[0])?;
                s[1] = remap_id(&mut self.outid, s[1])?;
                self.symbols.set(new_id, s)?;
            } else {
                self.symbols.set(new_id, [0; 4])?;
            }

            if !matches!(k, NS | NN | NAT | STR | DECL) {
                let slot = self.window.slot(n);
                self.window.slots[slot] = (n, new_id);
            }
        }

        for id in new_next..old_next {
            self.nodes.set(id, [0; 4])?;
            self.signatures.set(id, [0; 9])?;
            self.symbols.set(id, [0; 4])?;
        }

        {
            let outid = &mut self.outid;
            self.names.remap_values(&mut |id| remap_id(outid, id))?;
            self.decls.remap_values(&mut |id| remap_id(outid, id))?;
            m.remap_values(|id| remap_id(outid, id))?;
            for v in &mut self.special {
                *v = remap_id(outid, *v)?;
            }
            for v in &mut self.basis {
                *v = remap_id(outid, *v)?;
            }
            for v in &mut self.pin_ops {
                *v = remap_id(outid, *v)?;
            }
            for (v, _) in &mut self.pin_names {
                *v = remap_id(outid, *v)?;
            }
        }

        for id in 1..old_next {
            self.live.set(id, [0])?;
            self.outid.set(id, [0])?;
        }

        let reclaimed = old_next - new_next;
        self.next = new_next;
        self.stats.compactions += 1;
        self.stats.reclaimed_nodes += u64::from(reclaimed);
        Ok(reclaimed)
    }
    pub fn emit(
        &mut self,
        out: &mut dyn Write,
        mut pack: Option<&mut dyn Write>,
        window_bytes: usize,
    ) -> R<()> {
        use crate::wire::emit;
        let mut s = String::new();
        emit(out, &mut pack, [META, 0, 0, 0], 0, &self.header, &mut s)?;
        let mut counts = [1u32, 1, 0];
        let mut win = Window::new(window_bytes);
        for phase in 0..2 {
            for id in 1..self.next {
                if self.live.get(id)?[0] == 0 {
                    continue;
                }
                let n = self.nodes.get(id)?;
                let k = n[0];
                if matches!(k, LIST | DECL) || ((phase == 0) != (k <= NN)) {
                    continue;
                }
                let mut w = n;
                for i in 1..=arity(k) {
                    w[i] = self.outid.get(n[i])?[0]
                }
                let mut body = vec![];
                if matches!(k, NS | NAT | STR) {
                    body = self.blob.read(n[2], n[3])?
                }
                if k == CONST {
                    let name = self.alias(n[1])?;
                    w[1] = self.outid.get(name)?[0];
                    let mut list = n[2];
                    while list != 0 {
                        let l = self.nodes.get(list)?;
                        body.extend(self.outid.get(l[1])?[0].to_le_bytes());
                        list = l[2]
                    }
                    w[2] = n[2]
                }
                let family = family(k);
                let slot = win.slot(w);
                let (old, old_id) = win.slots[slot];
                if old == w && !matches!(k, NS | NAT | STR) {
                    self.outid.set(id, [old_id])?;
                    continue;
                }
                let new = counts[family];
                counts[family] = new
                    .checked_add(1)
                    .ok_or_else(|| bad("output ID overflow"))?;
                win.slots[slot] = (w, new);
                self.outid.set(id, [new])?;
                emit(out, &mut pack, w, new, &body, &mut s)?;
                self.stats.out[family] += 1;
            }
        }
        for id in 1..self.next {
            let n = self.nodes.get(id)?;
            if n[0] != DECL || self.live.get(id)?[0] == 0 {
                continue;
            }
            let mut j = self.decl_json(n)?;
            refs(&mut j, &mut |_, key, r| {
                let r = if key == "all" { self.alias(r)? } else { r };
                Ok(self.outid.get(r)?[0])
            })?;
            let mut body = String::new();
            j.render(&mut body);
            emit(out, &mut pack, [DECL, 0, 0, 0], 0, body.as_bytes(), &mut s)?;
            self.stats.out[3] += 1
        }
        Ok(())
    }
}
