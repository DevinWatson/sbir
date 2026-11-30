//! Clean-room, `#![forbid(unsafe_code)]`, zero-external-crate Lean 4 CIC kernel
//! for `sbir-cli --arena`.
//!
//! Fail-closed discipline:
//! - Returns `KernelVerdict::Accept` only when every declaration in the stream
//!   is type-checked and verified within fuel/depth limits, with at least one
//!   declaration and only standard axioms `{propext, Classical.choice, Quot.sound}`.
//! - Returns `KernelVerdict::Reject` on definite soundness/typing/structural errors.
//! - Returns `KernelVerdict::Decline` on unsupported constructs, unknown custom
//!   axioms, empty/meta-only streams, or fuel/depth exhaustion.

use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use sbir_core::bignat::BigNat;
use sbir_core::{InconclusiveReason, RejectReason, Verdict};
use sbir_format::{sha256::Sha256, MAX_LIMBS_CAP};

/// Standard axioms permitted in accepted streams.
pub const STD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Banned unsound axioms that must always be rejected (`exit 1`).
pub fn is_forbidden_axiom(name: &str) -> bool {
    matches!(name, "Lean.ofReduceBool" | "Lean.trustCompiler" | "sorryAx")
        || name.contains("_native.native_decide.ax_")
}

#[derive(Clone, Debug)]
pub enum KernelErr {
    Reject(RejectReason, usize, String),
    Decline(InconclusiveReason, usize, String),
}

impl KernelErr {
    pub fn into_exit(self) -> (Verdict, String) {
        match self {
            KernelErr::Reject(reason, line_no, msg) => (
                Verdict::Reject {
                    reason,
                    loc: line_no as u32,
                },
                format!("line {}: {}", line_no + 1, msg),
            ),
            KernelErr::Decline(reason, line_no, msg) => (
                Verdict::Inconclusive {
                    reason,
                    loc: line_no as u32,
                },
                format!("line {}: {}", line_no + 1, msg),
            ),
        }
    }
}

fn reject(line_no: usize, msg: impl Into<String>) -> KernelErr {
    KernelErr::Reject(RejectReason::BadDecl, line_no, msg.into())
}

fn decline(line_no: usize, reason: InconclusiveReason, msg: impl Into<String>) -> KernelErr {
    KernelErr::Decline(reason, line_no, msg.into())
}

// ============================================================================
// Universe Levels
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(usize),
}

impl Level {
    pub fn zero() -> Rc<Level> {
        Rc::new(Level::Zero)
    }

    pub fn succ(l: Rc<Level>) -> Rc<Level> {
        Rc::new(Level::Succ(l))
    }

    pub fn max(a: Rc<Level>, b: Rc<Level>) -> Rc<Level> {
        if a == b {
            return a;
        }
        match (a.as_ref(), b.as_ref()) {
            (Level::Zero, _) => b,
            (_, Level::Zero) => a,
            (Level::Succ(x), Level::Succ(y)) => Self::succ(Self::max(x.clone(), y.clone())),
            _ => Rc::new(Level::Max(a, b)),
        }
    }

    pub fn imax(a: Rc<Level>, b: Rc<Level>) -> Rc<Level> {
        if a == b {
            return a;
        }
        match b.as_ref() {
            Level::Zero => Self::zero(),
            Level::Succ(_) => Self::max(a, b),
            _ => match a.as_ref() {
                Level::Zero => b,
                _ => Rc::new(Level::IMax(a, b)),
            },
        }
    }

    pub fn param(idx: usize) -> Rc<Level> {
        Rc::new(Level::Param(idx))
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Level::Zero)
    }

    pub fn subst_params(l: &Rc<Level>, args: &[Rc<Level>]) -> Rc<Level> {
        match l.as_ref() {
            Level::Zero => l.clone(),
            Level::Param(i) => args.get(*i).cloned().unwrap_or_else(|| l.clone()),
            Level::Succ(x) => Self::succ(Self::subst_params(x, args)),
            Level::Max(a, b) => Self::max(Self::subst_params(a, args), Self::subst_params(b, args)),
            Level::IMax(a, b) => {
                Self::imax(Self::subst_params(a, args), Self::subst_params(b, args))
            }
        }
    }

    fn subst_one_param(l: &Rc<Level>, p: usize, rep: &Rc<Level>) -> Rc<Level> {
        match l.as_ref() {
            Level::Zero => l.clone(),
            Level::Param(i) => {
                if *i == p {
                    rep.clone()
                } else {
                    l.clone()
                }
            }
            Level::Succ(x) => Self::succ(Self::subst_one_param(x, p, rep)),
            Level::Max(a, b) => Self::max(
                Self::subst_one_param(a, p, rep),
                Self::subst_one_param(b, p, rep),
            ),
            Level::IMax(a, b) => Self::imax(
                Self::subst_one_param(a, p, rep),
                Self::subst_one_param(b, p, rep),
            ),
        }
    }
}

/// Find a `Param(p)` in the second argument of an `IMax(_, b)` where `b` is not
/// trivially zero or nonzero.
fn find_imax_param(l: &Level) -> Option<usize> {
    match l {
        Level::Zero | Level::Param(_) => None,
        Level::Succ(x) => find_imax_param(x),
        Level::Max(a, b) => find_imax_param(a).or_else(|| find_imax_param(b)),
        Level::IMax(a, b) => find_imax_param(a)
            .or_else(|| find_imax_param(b))
            .or_else(|| first_param(b)),
    }
}

fn first_param(l: &Level) -> Option<usize> {
    match l {
        Level::Zero => None,
        Level::Param(p) => Some(*p),
        Level::Succ(x) => first_param(x),
        Level::Max(a, b) | Level::IMax(a, b) => first_param(a).or_else(|| first_param(b)),
    }
}

/// Flatten an `IMax`-free level into a list of `(Option<param_idx>, offset)` atoms.
fn to_max_atoms(l: &Level, offset: u32, out: &mut Vec<(Option<usize>, u32)>) {
    match l {
        Level::Zero => out.push((None, offset)),
        Level::Param(p) => out.push((Some(*p), offset)),
        Level::Succ(x) => to_max_atoms(x, offset.saturating_add(1), out),
        Level::Max(a, b) => {
            to_max_atoms(a, offset, out);
            to_max_atoms(b, offset, out);
        }
        Level::IMax(_, b) => {
            if b.is_zero() {
                out.push((None, offset));
            } else {
                // Only called after all IMax params have been split.
                to_max_atoms(b, offset, out);
            }
        }
    }
}

/// Check `u <= v` for all universe parameter assignments.
pub fn level_leq(
    u: &Rc<Level>,
    v: &Rc<Level>,
    fuel: &mut usize,
    line_no: usize,
) -> Result<bool, KernelErr> {
    if *fuel == 0 {
        return Err(decline(
            line_no,
            InconclusiveReason::LevelBudgetExceeded,
            "universe level comparison fuel exhausted",
        ));
    }
    *fuel -= 1;

    if u == v || u.is_zero() {
        return Ok(true);
    }

    if let Some(p) = find_imax_param(u).or_else(|| find_imax_param(v)) {
        // Case 1: Param(p) = 0
        let z = Level::zero();
        let u0 = Level::subst_one_param(u, p, &z);
        let v0 = Level::subst_one_param(v, p, &z);
        if !level_leq(&u0, &v0, fuel, line_no)? {
            return Ok(false);
        }
        // Case 2: Param(p) = Succ(Param(p)) (>= 1)
        let s = Level::succ(Level::param(p));
        let u1 = Level::subst_one_param(u, p, &s);
        let v1 = Level::subst_one_param(v, p, &s);
        return level_leq(&u1, &v1, fuel, line_no);
    }

    let mut lhs = Vec::new();
    let mut rhs = Vec::new();
    to_max_atoms(u, 0, &mut lhs);
    to_max_atoms(v, 0, &mut rhs);

    for (la, lk) in lhs {
        if la.is_none() && lk == 0 {
            continue;
        }
        let covered = rhs.iter().any(|&(ra, rk)| match la {
            None => lk <= rk,
            Some(p) => ra == Some(p) && lk <= rk,
        });
        if !covered {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn level_eq(
    u: &Rc<Level>,
    v: &Rc<Level>,
    fuel: &mut usize,
    line_no: usize,
) -> Result<bool, KernelErr> {
    if u == v {
        return Ok(true);
    }
    Ok(level_leq(u, v, fuel, line_no)? && level_leq(v, u, fuel, line_no)?)
}

// ============================================================================
// Expressions
// ============================================================================

pub type Expr = Rc<ExprNode>;

#[derive(Clone, Debug, Eq)]
pub enum ExprNode {
    BVar(u32),
    FVar(u32),
    Sort(Rc<Level>),
    Const(usize, Vec<Rc<Level>>),
    App(Expr, Expr),
    Lam(Expr, Expr),
    Pi(Expr, Expr),
    Let(Expr, Expr, Expr),
    Proj(usize, u32, Expr),
    NatVal(BigNat),
    /// String literal (only constructible under `--enable-str-lit`).
    StrVal(Rc<str>),
}

impl PartialEq for ExprNode {
    fn eq(&self, other: &Self) -> bool {
        let mut todo = vec![(self, other)];
        let mut seen = HashSet::new();
        while let Some((a, b)) = todo.pop() {
            if std::ptr::eq(a, b) || !seen.insert((a as *const Self, b as *const Self)) {
                continue;
            }
            match (a, b) {
                (Self::BVar(i), Self::BVar(j)) | (Self::FVar(i), Self::FVar(j)) if i == j => {}
                (Self::Sort(u), Self::Sort(v)) if u == v => {}
                (Self::Const(i, u), Self::Const(j, v)) if i == j && u == v => {}
                (Self::NatVal(i), Self::NatVal(j)) if i == j => {}
                (Self::StrVal(i), Self::StrVal(j)) if i == j => {}
                (Self::App(f, x), Self::App(g, y))
                | (Self::Pi(f, x), Self::Pi(g, y))
                | (Self::Lam(f, x), Self::Lam(g, y)) => {
                    todo.push((x, y));
                    todo.push((f, g));
                }
                (Self::Let(t, v, x), Self::Let(s, w, y)) => {
                    todo.push((x, y));
                    todo.push((v, w));
                    todo.push((t, s));
                }
                (Self::Proj(i, k, x), Self::Proj(j, l, y)) if i == j && k == l => todo.push((x, y)),
                _ => return false,
            }
        }
        true
    }
}

pub fn has_loose_bvars(e: &Expr, depth: u32) -> bool {
    // Compute the minimum number of enclosing binders needed by each node.
    // This is independent of where that node occurs in the shared DAG.
    fn needed(e: &Expr, memo: &mut HashMap<usize, u64>) -> u64 {
        let key = Rc::as_ptr(e) as usize;
        if let Some(&n) = memo.get(&key) {
            return n;
        }
        let n = match e.as_ref() {
            ExprNode::BVar(k) => u64::from(*k) + 1,
            ExprNode::FVar(_) | ExprNode::Sort(_) | ExprNode::Const(..) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => 0,
            ExprNode::App(f, a) => needed(f, memo).max(needed(a, memo)),
            ExprNode::Lam(t, b) | ExprNode::Pi(t, b) => {
                needed(t, memo).max(needed(b, memo).saturating_sub(1))
            }
            ExprNode::Let(t, v, b) => needed(t, memo)
                .max(needed(v, memo))
                .max(needed(b, memo).saturating_sub(1)),
            ExprNode::Proj(_, _, s) => needed(s, memo),
        };
        memo.insert(key, n);
        n
    }
    needed(e, &mut HashMap::new()) > u64::from(depth)
}

/// Instantiate `BVar(0)` in `e` with `val` (assuming `val` has no loose bvars).
pub fn instantiate(e: &Expr, val: &Expr) -> Expr {
    let mut memo: HashMap<(usize, u32), Expr> = HashMap::new();
    instantiate_rec(e, val, 0, &mut memo)
}

fn instantiate_rec(
    e: &Expr,
    val: &Expr,
    depth: u32,
    memo: &mut HashMap<(usize, u32), Expr>,
) -> Expr {
    let key = (Rc::as_ptr(e) as usize, depth);
    if let Some(c) = memo.get(&key) {
        return c.clone();
    }
    let res = match e.as_ref() {
        ExprNode::BVar(k) => match (*k).cmp(&depth) {
            std::cmp::Ordering::Equal => val.clone(),
            std::cmp::Ordering::Greater => Rc::new(ExprNode::BVar(*k - 1)),
            std::cmp::Ordering::Less => e.clone(),
        },
        ExprNode::FVar(_) | ExprNode::Sort(_) | ExprNode::Const(_, _) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => {
            e.clone()
        }
        ExprNode::App(f, a) => {
            let nf = instantiate_rec(f, val, depth, memo);
            let na = instantiate_rec(a, val, depth, memo);
            if Rc::ptr_eq(&nf, f) && Rc::ptr_eq(&na, a) {
                e.clone()
            } else {
                Rc::new(ExprNode::App(nf, na))
            }
        }
        ExprNode::Lam(t, b) => {
            let nt = instantiate_rec(t, val, depth, memo);
            let nb = instantiate_rec(b, val, depth + 1, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Lam(nt, nb))
            }
        }
        ExprNode::Pi(t, b) => {
            let nt = instantiate_rec(t, val, depth, memo);
            let nb = instantiate_rec(b, val, depth + 1, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Pi(nt, nb))
            }
        }
        ExprNode::Let(t, v, b) => {
            let nt = instantiate_rec(t, val, depth, memo);
            let nv = instantiate_rec(v, val, depth, memo);
            let nb = instantiate_rec(b, val, depth + 1, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nv, v) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Let(nt, nv, nb))
            }
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = instantiate_rec(s, val, depth, memo);
            if Rc::ptr_eq(&ns, s) {
                e.clone()
            } else {
                Rc::new(ExprNode::Proj(*ind, *idx, ns))
            }
        }
    };
    memo.insert(key, res.clone());
    res
}

/// Replace `FVar(fvar_id)` with `BVar(depth)` (to re-abstract a binder).
pub fn abstract_fvar(e: &Expr, fvar_id: u32) -> Expr {
    let mut memo: HashMap<(usize, u32), Expr> = HashMap::new();
    abstract_fvar_rec(e, fvar_id, 0, &mut memo)
}

fn abstract_fvar_rec(
    e: &Expr,
    fvar_id: u32,
    depth: u32,
    memo: &mut HashMap<(usize, u32), Expr>,
) -> Expr {
    let key = (Rc::as_ptr(e) as usize, depth);
    if let Some(c) = memo.get(&key) {
        return c.clone();
    }
    let res = match e.as_ref() {
        ExprNode::FVar(id) if *id == fvar_id => Rc::new(ExprNode::BVar(depth)),
        ExprNode::BVar(_)
        | ExprNode::FVar(_)
        | ExprNode::Sort(_)
        | ExprNode::Const(_, _)
        | ExprNode::NatVal(_) | ExprNode::StrVal(_) => e.clone(),
        ExprNode::App(f, a) => {
            let nf = abstract_fvar_rec(f, fvar_id, depth, memo);
            let na = abstract_fvar_rec(a, fvar_id, depth, memo);
            if Rc::ptr_eq(&nf, f) && Rc::ptr_eq(&na, a) {
                e.clone()
            } else {
                Rc::new(ExprNode::App(nf, na))
            }
        }
        ExprNode::Lam(t, b) => {
            let nt = abstract_fvar_rec(t, fvar_id, depth, memo);
            let nb = abstract_fvar_rec(b, fvar_id, depth + 1, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Lam(nt, nb))
            }
        }
        ExprNode::Pi(t, b) => {
            let nt = abstract_fvar_rec(t, fvar_id, depth, memo);
            let nb = abstract_fvar_rec(b, fvar_id, depth + 1, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Pi(nt, nb))
            }
        }
        ExprNode::Let(t, v, b) => {
            let nt = abstract_fvar_rec(t, fvar_id, depth, memo);
            let nv = abstract_fvar_rec(v, fvar_id, depth, memo);
            let nb = abstract_fvar_rec(b, fvar_id, depth + 1, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nv, v) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Let(nt, nv, nb))
            }
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = abstract_fvar_rec(s, fvar_id, depth, memo);
            if Rc::ptr_eq(&ns, s) {
                e.clone()
            } else {
                Rc::new(ExprNode::Proj(*ind, *idx, ns))
            }
        }
    };
    memo.insert(key, res.clone());
    res
}

/// Replace `FVar(fvar_id)` with `val` (closed expression).
pub fn subst_fvar(e: &Expr, fvar_id: u32, val: &Expr) -> Expr {
    let mut memo: HashMap<usize, Expr> = HashMap::new();
    subst_fvar_rec(e, fvar_id, val, &mut memo)
}

fn subst_fvar_rec(e: &Expr, fvar_id: u32, val: &Expr, memo: &mut HashMap<usize, Expr>) -> Expr {
    let key = Rc::as_ptr(e) as usize;
    if let Some(c) = memo.get(&key) {
        return c.clone();
    }
    let res = match e.as_ref() {
        ExprNode::FVar(id) if *id == fvar_id => val.clone(),
        ExprNode::BVar(_)
        | ExprNode::FVar(_)
        | ExprNode::Sort(_)
        | ExprNode::Const(_, _)
        | ExprNode::NatVal(_) | ExprNode::StrVal(_) => e.clone(),
        ExprNode::App(f, a) => {
            let nf = subst_fvar_rec(f, fvar_id, val, memo);
            let na = subst_fvar_rec(a, fvar_id, val, memo);
            if Rc::ptr_eq(&nf, f) && Rc::ptr_eq(&na, a) {
                e.clone()
            } else {
                Rc::new(ExprNode::App(nf, na))
            }
        }
        ExprNode::Lam(t, b) => {
            let nt = subst_fvar_rec(t, fvar_id, val, memo);
            let nb = subst_fvar_rec(b, fvar_id, val, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Lam(nt, nb))
            }
        }
        ExprNode::Pi(t, b) => {
            let nt = subst_fvar_rec(t, fvar_id, val, memo);
            let nb = subst_fvar_rec(b, fvar_id, val, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Pi(nt, nb))
            }
        }
        ExprNode::Let(t, v, b) => {
            let nt = subst_fvar_rec(t, fvar_id, val, memo);
            let nv = subst_fvar_rec(v, fvar_id, val, memo);
            let nb = subst_fvar_rec(b, fvar_id, val, memo);
            if Rc::ptr_eq(&nt, t) && Rc::ptr_eq(&nv, v) && Rc::ptr_eq(&nb, b) {
                e.clone()
            } else {
                Rc::new(ExprNode::Let(nt, nv, nb))
            }
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = subst_fvar_rec(s, fvar_id, val, memo);
            if Rc::ptr_eq(&ns, s) {
                e.clone()
            } else {
                Rc::new(ExprNode::Proj(*ind, *idx, ns))
            }
        }
    };
    memo.insert(key, res.clone());
    res
}

pub fn subst_level_params(e: &Expr, args: &[Rc<Level>]) -> Expr {
    if args.is_empty() {
        return e.clone();
    }
    let mut memo: HashMap<usize, Expr> = HashMap::new();
    subst_level_params_rec(e, args, &mut memo)
}

fn subst_level_params_rec(e: &Expr, args: &[Rc<Level>], memo: &mut HashMap<usize, Expr>) -> Expr {
    let key = Rc::as_ptr(e) as usize;
    if let Some(c) = memo.get(&key) {
        return c.clone();
    }
    let res = match e.as_ref() {
        ExprNode::BVar(_) | ExprNode::FVar(_) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => e.clone(),
        ExprNode::Sort(l) => Rc::new(ExprNode::Sort(Level::subst_params(l, args))),
        ExprNode::Const(d, us) => {
            let nus: Vec<Rc<Level>> = us.iter().map(|u| Level::subst_params(u, args)).collect();
            Rc::new(ExprNode::Const(*d, nus))
        }
        ExprNode::App(f, a) => Rc::new(ExprNode::App(
            subst_level_params_rec(f, args, memo),
            subst_level_params_rec(a, args, memo),
        )),
        ExprNode::Lam(t, b) => Rc::new(ExprNode::Lam(
            subst_level_params_rec(t, args, memo),
            subst_level_params_rec(b, args, memo),
        )),
        ExprNode::Pi(t, b) => Rc::new(ExprNode::Pi(
            subst_level_params_rec(t, args, memo),
            subst_level_params_rec(b, args, memo),
        )),
        ExprNode::Let(t, v, b) => Rc::new(ExprNode::Let(
            subst_level_params_rec(t, args, memo),
            subst_level_params_rec(v, args, memo),
            subst_level_params_rec(b, args, memo),
        )),
        ExprNode::Proj(ind, idx, s) => Rc::new(ExprNode::Proj(
            *ind,
            *idx,
            subst_level_params_rec(s, args, memo),
        )),
    };
    memo.insert(key, res.clone());
    res
}

fn contains_any_const(e: &Expr, targets: &[usize]) -> bool {
    let mut seen: HashSet<usize> = HashSet::new();
    contains_any_const_rec(e, targets, &mut seen)
}

fn contains_any_const_rec(e: &Expr, targets: &[usize], seen: &mut HashSet<usize>) -> bool {
    let ptr = Rc::as_ptr(e) as usize;
    if !seen.insert(ptr) {
        return false;
    }
    match e.as_ref() {
        ExprNode::Const(d, _) => targets.contains(d),
        ExprNode::BVar(_) | ExprNode::FVar(_) | ExprNode::Sort(_) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => false,
        ExprNode::App(f, a) => {
            contains_any_const_rec(f, targets, seen) || contains_any_const_rec(a, targets, seen)
        }
        ExprNode::Lam(t, b) | ExprNode::Pi(t, b) => {
            contains_any_const_rec(t, targets, seen) || contains_any_const_rec(b, targets, seen)
        }
        ExprNode::Let(t, v, b) => {
            contains_any_const_rec(t, targets, seen)
                || contains_any_const_rec(v, targets, seen)
                || contains_any_const_rec(b, targets, seen)
        }
        ExprNode::Proj(_, _, s) => contains_any_const_rec(s, targets, seen),
    }
}

fn collect_app_spine<'a>(mut e: &'a Expr, args: &mut Vec<&'a Expr>) -> &'a Expr {
    while let ExprNode::App(f, a) = e.as_ref() {
        args.push(a);
        e = f;
    }
    args.reverse();
    e
}

fn mk_app_spine(mut head: Expr, args: &[Expr]) -> Expr {
    for a in args {
        head = Rc::new(ExprNode::App(head, a.clone()));
    }
    head
}

// ============================================================================
// Environment & Declarations
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

#[derive(Clone, Debug)]
pub struct IndInfo {
    pub is_structure: bool,
    pub num_params: usize,
    pub num_indices: usize,
    pub is_prop: bool,
    pub ctors: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct CtorInfo {
    pub ind_id: usize,
    pub num_params: usize,
    pub num_fields: usize,
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor_id: usize,
    pub nfields: usize,
    pub rhs: Expr,
}

#[derive(Clone, Debug)]
pub struct RecInfo {
    pub ind_id: usize,
    pub num_params: usize,
    pub num_indices: usize,
    pub num_motives: usize,
    pub num_minors: usize,
    pub is_k: bool,
    pub rules: Vec<RecRule>,
}

#[derive(Clone, Debug)]
pub enum DeclKind {
    Axiom,
    Def {
        value: Expr,
        height: u32,
        is_opaque: bool,
    },
    Thm,
    Inductive(IndInfo),
    Ctor(CtorInfo),
    Rec(RecInfo),
    Quot(QuotKind),
}

#[derive(Clone, Debug)]
pub struct Decl {
    pub name: String,
    pub nparams: usize,
    pub ty: Expr,
    pub kind: DeclKind,
}

/// Verified ids of the declarations string literals depend on.
#[derive(Clone, Debug)]
pub struct StrPrims {
    pub string: usize,
    pub char_id: usize,
    pub nil: usize,
    pub cons: usize,
    pub of_nat: usize,
    pub of_list: usize,
}

/// Lean 4 kernel GMP-accelerated `Nat` operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NatOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Gcd,
    Beq,
    Ble,
    Land,
    Lor,
    Xor,
    Shl,
    Shr,
    Pow,
    Log2,
}

impl NatOp {
    fn from_name(n: &str) -> Option<Self> {
        Some(match n {
            "Nat.add" => Self::Add,
            "Nat.sub" => Self::Sub,
            "Nat.mul" => Self::Mul,
            "Nat.div" => Self::Div,
            "Nat.mod" => Self::Mod,
            "Nat.gcd" => Self::Gcd,
            "Nat.beq" => Self::Beq,
            "Nat.ble" => Self::Ble,
            "Nat.land" => Self::Land,
            "Nat.lor" => Self::Lor,
            "Nat.xor" => Self::Xor,
            "Nat.shiftLeft" => Self::Shl,
            "Nat.shiftRight" => Self::Shr,
            "Nat.pow" => Self::Pow,
            "Nat.log2" => Self::Log2,
            _ => return None,
        })
    }

    fn arity(self) -> usize {
        if self == Self::Log2 {
            1
        } else {
            2
        }
    }
}

/// Merkle digests (SHA-256, hex) of the genuine Lean 4.37 `Nat.*` primitive
/// declarations: each digest covers the declaration's name, type and body
/// together with the digests of every declaration it references. A
/// declaration whose name matches but whose digest differs is NOT accelerated
/// and keeps pure delta semantics (fail-closed).
pub const NAT_PRIM_DIGESTS: &[(&str, &str)] = &[
    ("Nat.add", "d5c6738025bc033d0add85a69f2f0a50499ca16c0eeda829a8e0705d89d70423"),
    ("Nat.sub", "257c53083c1f9926a890fd72c152620d4b119df73fd663977a1d72609c623551"),
    ("Nat.mul", "0d90847947d914c45b61ce9cc9c7049439e188b00b9ac1024ca67e64c2c25128"),
    ("Nat.beq", "22f719a151f08a1cc17bc03e7d9583b57f70e47287c5e5588694d9b6c3840add"),
    ("Nat.ble", "e21b9ddfcf6ed67d4235f5b8f861d643d0625d454ca9073452d11f7a03d4ff0b"),
    ("Nat.div", "b7149369919362f439338b8fe7b879497c08dcab40ae5f8e0a6308c5026d170b"),
    ("Nat.mod", "d1f320ebbdd3e55377ca852340dd1efb7bdd9a71572b8e3ef68a8577db62e208"),
    ("Nat.gcd", "4eccc5515dfedf7bb7e28dacde93c9d67bdbaed44fabdfcb2c9b2561bb4e3fc2"),
    ("Nat.land", "fd9154a03ebed696b93fdfcf323f816040c17eb25d355908ee6e57efd4843c82"),
    ("Nat.lor", "18dcd3621a646447d05b51784ad5c78f3ef36ce89dfdd80be0327b8974780858"),
    ("Nat.xor", "75ce804e2140fabd812b07491d5a251efc46780fb27a4f070dcf4154ed294826"),
    ("Nat.shiftLeft", "0d56a045f0f814d10f06e9f4596147fb4ddc3ca7f8025ada99ba1b29f62a1900"),
    ("Nat.shiftRight", "ba29f2926472cf5e08f59f85783c30f7842a138603dc7cff7b6e98f586d09cc8"),
    ("Nat.pow", "bf3c57747246196ed06c7b359cbe8f27a1b88b8140399bc6797531fb6cb8611f"),
    ("Nat.log2", "1cd7b923455553e395177cf45616ab5fc14d53aa0079776a3b8b6b5c97485c98"),
];

fn digest_u64(h: &mut Sha256, v: u64) {
    h.update_u64_le(v);
}

fn digest_str(h: &mut Sha256, s: &str) {
    digest_u64(h, s.len() as u64);
    h.update(s.as_bytes());
}

fn level_digest(h: &mut Sha256, l: &Level) {
    match l {
        Level::Zero => h.update_u8(0),
        Level::Succ(a) => {
            h.update_u8(1);
            level_digest(h, a);
        }
        Level::Max(a, b) => {
            h.update_u8(2);
            level_digest(h, a);
            level_digest(h, b);
        }
        Level::IMax(a, b) => {
            h.update_u8(3);
            level_digest(h, a);
            level_digest(h, b);
        }
        Level::Param(i) => {
            h.update_u8(4);
            digest_u64(h, *i as u64);
        }
    }
}

impl KernelEnv {
    /// Hex Merkle digest of declaration `id` (see [`NAT_PRIM_DIGESTS`]).
    pub fn decl_digest_hex(&mut self, id: usize) -> String {
        use std::fmt::Write as _;
        let d = self.decl_digest(id);
        let mut s = String::with_capacity(d.len() * 2);
        for b in d {
            let _ = write!(&mut s, "{b:02x}");
        }
        s
    }

    fn decl_digest(&mut self, id: usize) -> [u8; 32] {
        if let Some(d) = self.digest_memo.get(&id) {
            return *d;
        }
        let decl = self.decls[id].clone();
        let mut h = Sha256::new();
        digest_str(&mut h, &decl.name);
        digest_u64(&mut h, decl.nparams as u64);
        let mut ememo: HashMap<usize, [u8; 32]> = HashMap::new();
        let ty = self.expr_digest(&decl.ty, &mut ememo);
        h.update(&ty);
        match &decl.kind {
            DeclKind::Axiom => h.update_u8(20),
            DeclKind::Def { value, is_opaque, .. } => {
                h.update_u8(21);
                h.update_u8(u8::from(*is_opaque));
                let v = self.expr_digest(value, &mut ememo);
                h.update(&v);
            }
            DeclKind::Thm => h.update_u8(22),
            // Inductive / constructor / recursor digests deliberately omit
            // anything that can refer back to the declaration itself
            // (constructor lists, recursor rules); those are validated by
            // the inductive checker.
            DeclKind::Inductive(i) => {
                h.update_u8(23);
                digest_u64(&mut h, i.num_params as u64);
                digest_u64(&mut h, i.num_indices as u64);
                h.update_u8(u8::from(i.is_prop));
            }
            DeclKind::Ctor(c) => {
                h.update_u8(24);
                digest_u64(&mut h, c.num_params as u64);
                digest_u64(&mut h, c.num_fields as u64);
            }
            DeclKind::Rec(r) => {
                h.update_u8(25);
                digest_u64(&mut h, r.num_params as u64);
                digest_u64(&mut h, r.rules.len() as u64);
            }
            DeclKind::Quot(q) => {
                h.update_u8(26);
                h.update_u8(*q as u8);
            }
        }
        let d = h.finalize();
        self.digest_memo.insert(id, d);
        d
    }

    fn expr_digest(&mut self, e: &Expr, memo: &mut HashMap<usize, [u8; 32]>) -> [u8; 32] {
        let key = Rc::as_ptr(e) as usize;
        if let Some(d) = memo.get(&key) {
            return *d;
        }
        let mut h = Sha256::new();
        match e.as_ref() {
            ExprNode::BVar(i) => {
                h.update_u8(0);
                digest_u64(&mut h, u64::from(*i));
            }
            ExprNode::FVar(i) => {
                h.update_u8(1);
                digest_u64(&mut h, u64::from(*i));
            }
            ExprNode::Sort(l) => {
                h.update_u8(2);
                level_digest(&mut h, l);
            }
            ExprNode::Const(id, us) => {
                h.update_u8(3);
                let d = self.decl_digest(*id);
                h.update(&d);
                digest_u64(&mut h, us.len() as u64);
                for l in us {
                    level_digest(&mut h, l);
                }
            }
            ExprNode::App(f, a) => {
                h.update_u8(4);
                let (x, y) = (self.expr_digest(f, memo), self.expr_digest(a, memo));
                h.update(&x);
                h.update(&y);
            }
            ExprNode::Lam(t, b) | ExprNode::Pi(t, b) => {
                h.update_u8(if matches!(e.as_ref(), ExprNode::Lam(..)) { 5 } else { 6 });
                let (x, y) = (self.expr_digest(t, memo), self.expr_digest(b, memo));
                h.update(&x);
                h.update(&y);
            }
            ExprNode::Let(t, v, b) => {
                h.update_u8(7);
                for c in [t, v, b] {
                    let d = self.expr_digest(c, memo);
                    h.update(&d);
                }
            }
            ExprNode::Proj(ind, i, s) => {
                h.update_u8(8);
                let d = self.decl_digest(*ind);
                h.update(&d);
                digest_u64(&mut h, u64::from(*i));
                let sd = self.expr_digest(s, memo);
                h.update(&sd);
            }
            ExprNode::NatVal(n) => {
                h.update_u8(9);
                digest_u64(&mut h, n.limbs.len() as u64);
                for l in &n.limbs {
                    h.update_u32_le(*l);
                }
            }
            ExprNode::StrVal(s) => {
                h.update_u8(10);
                digest_str(&mut h, s);
            }
        }
        let d = h.finalize();
        memo.insert(key, d);
        d
    }

    /// Called after a definition is verified and added: if it is a genuine
    /// Lean 4.37 `Nat.*` primitive (by Merkle digest) enable literal
    /// acceleration for it.
    pub fn note_possible_nat_prim(&mut self, id: usize) {
        let name = self.decls[id].name.clone();
        let Some(op) = NatOp::from_name(&name) else {
            return;
        };
        if !matches!(self.decls[id].kind, DeclKind::Def { .. }) {
            return;
        }
        let hex = self.decl_digest_hex(id);
        let genuine = self.nat_id.is_some()
            && NAT_PRIM_DIGESTS
                .iter()
                .any(|(n, d)| *n == name.as_str() && *d == hex.as_str());
        self.nat_prim_log.push((name.clone(), hex.clone()));
        if self.print_nat_prim_digests {
            eprintln!("NATPRIM {} {} genuine={}", name, hex, genuine);
        }
        if genuine {
            self.nat_ops.insert(id, op);
        }
    }
}

pub struct KernelEnv {
    pub decls: Vec<Decl>,
    pub name_to_id: HashMap<String, usize>,
    pub nat_id: Option<usize>,
    pub nat_zero_id: Option<usize>,
    pub nat_succ_id: Option<usize>,
    /// Opt-in (`--enable-str-lit`): permit `StrVal` literals.
    pub str_lit: bool,
    /// Diagnostic (`--print-nat-prim-digests`): log every `Nat.*` primitive candidate.
    pub print_nat_prim_digests: bool,
    /// Declarations proven (by Merkle digest) to be the genuine Lean 4.37
    /// `Nat.*` primitives whose literal arithmetic the kernel may accelerate.
    pub nat_ops: HashMap<usize, NatOp>,
    /// `(name, digest-hex)` of every candidate `Nat.*` primitive seen.
    pub nat_prim_log: Vec<(String, String)>,
    digest_memo: HashMap<usize, [u8; 32]>,
    pub non_std_axioms: Vec<String>,
}

impl KernelEnv {
    pub fn new() -> Self {
        Self {
            decls: Vec::new(),
            name_to_id: HashMap::new(),
            nat_id: None,
            nat_zero_id: None,
            nat_succ_id: None,
            str_lit: false,
            print_nat_prim_digests: false,
            nat_ops: HashMap::new(),
            nat_prim_log: Vec::new(),
            digest_memo: HashMap::new(),
            non_std_axioms: Vec::new(),
        }
    }

    pub fn add_decl(&mut self, decl: Decl) -> usize {
        let id = self.decls.len();
        self.name_to_id.insert(decl.name.clone(), id);
        self.decls.push(decl);
        id
    }
}

// ============================================================================
// Type Checker & Reduction Engine
// ============================================================================

#[derive(Clone, Debug)]
struct LocalDecl {
    id: u32,
    ty: Expr,
    val: Option<Expr>,
}

// Owning the key prevents allocation-address reuse while a result is cached.
#[derive(Clone)]
struct NodeKey(Expr);

impl PartialEq for NodeKey {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for NodeKey {}

impl Hash for NodeKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).hash(state);
    }
}

pub struct Checker<'a> {
    pub env: &'a KernelEnv,
    ctx: Vec<LocalDecl>,
    inferred: HashMap<(u32, NodeKey), Expr>,
    reduced: HashMap<(u32, bool, NodeKey), Expr>,
    equal: HashMap<(u32, NodeKey, NodeKey), bool>,
    next_fvar: u32,
    str_prims: Option<StrPrims>,
    infer_fuel: usize,
    whnf_fuel: usize,
    def_eq_fuel: usize,
    level_fuel: usize,
    depth: usize,
    line_no: usize,
}

const MAX_DEPTH: usize = 4096;
const MAX_CACHE_ENTRIES: usize = 262_144;
const INIT_INFER_FUEL: usize = 20_000_000;
const INIT_WHNF_FUEL: usize = 20_000_000;
const INIT_DEF_EQ_FUEL: usize = 20_000_000;
const INIT_LEVEL_FUEL: usize = 2_000_000;

impl<'a> Checker<'a> {
    pub fn new(env: &'a KernelEnv, line_no: usize) -> Self {
        Self {
            env,
            ctx: Vec::new(),
            inferred: HashMap::new(),
            reduced: HashMap::new(),
            equal: HashMap::new(),
            next_fvar: 1,
            str_prims: None,
            infer_fuel: INIT_INFER_FUEL,
            whnf_fuel: INIT_WHNF_FUEL,
            def_eq_fuel: INIT_DEF_EQ_FUEL,
            level_fuel: INIT_LEVEL_FUEL,
            depth: 0,
            line_no,
        }
    }

    fn push_local(&mut self, ty: Expr, val: Option<Expr>) -> u32 {
        let id = self.next_fvar;
        self.next_fvar += 1;
        self.ctx.push(LocalDecl { id, ty, val });
        id
    }

    // IDs are fresh for the lifetime of this checker. The newest local
    // uniquely identifies its entire immutable telescope, including let values.
    fn context_id(&self) -> u32 {
        self.ctx.last().map_or(0, |local| local.id)
    }

    fn pop_local(&mut self) {
        self.ctx.pop();
    }

    fn lookup_local(&self, id: u32) -> Option<&LocalDecl> {
        self.ctx.iter().rev().find(|d| d.id == id)
    }

    fn enter(&mut self) -> Result<(), KernelErr> {
        if self.depth >= MAX_DEPTH {
            return Err(decline(
                self.line_no,
                InconclusiveReason::AstDepthLimit,
                "kernel recursion depth limit exceeded",
            ));
        }
        self.depth += 1;
        Ok(())
    }

    fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub fn whnf(&mut self, e: &Expr) -> Result<Expr, KernelErr> {
        self.whnf_impl(e, true)
    }

    fn whnf_core(&mut self, e: &Expr) -> Result<Expr, KernelErr> {
        self.whnf_impl(e, false)
    }

    fn whnf_impl(&mut self, e: &Expr, unfold_delta: bool) -> Result<Expr, KernelErr> {
        let key = (self.context_id(), unfold_delta, NodeKey(e.clone()));
        if let Some(result) = self.reduced.get(&key) {
            return Ok(result.clone());
        }
        self.enter()?;
        let result = self.whnf_uncached(e, unfold_delta);
        self.leave();
        let result = result?;
        if self.reduced.len() >= MAX_CACHE_ENTRIES {
            self.reduced.clear();
        }
        self.reduced.insert(key, result.clone());
        Ok(result)
    }

    fn whnf_uncached(&mut self, e: &Expr, unfold_delta: bool) -> Result<Expr, KernelErr> {
        let mut cur = e.clone();
        loop {
            if self.whnf_fuel == 0 {
                return Err(decline(
                    self.line_no,
                    InconclusiveReason::StepBudgetExceeded,
                    "WHNF reduction fuel exhausted",
                ));
            }
            self.whnf_fuel -= 1;

            match cur.as_ref().clone() {
                ExprNode::FVar(id) => {
                    if let Some(local) = self.lookup_local(id) {
                        if let Some(v) = &local.val {
                            cur = v.clone();
                            continue;
                        }
                    }
                    return Ok(cur);
                }
                ExprNode::Let(_, val, body) => {
                    cur = instantiate(&body, &val);
                    continue;
                }
                ExprNode::Proj(ind_id, idx, s) => {
                    let mut ws = self.whnf_impl(&s, true)?;
                    if let ExprNode::StrVal(sv) = ws.as_ref() {
                        let sv = sv.clone();
                        let ex = self.str_expand(&sv)?;
                        ws = self.whnf_impl(&ex, true)?;
                    }
                    let mut args = Vec::new();
                    let head = collect_app_spine(&ws, &mut args);
                    if let ExprNode::Const(cid, _) = head.as_ref() {
                        if let Some(decl) = self.env.decls.get(*cid) {
                            if let DeclKind::Ctor(ci) = &decl.kind {
                                if ci.ind_id == ind_id {
                                    let pos = ci.num_params + (idx as usize);
                                    if pos < args.len() {
                                        cur = args[pos].clone();
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    return Ok(Rc::new(ExprNode::Proj(ind_id, idx, ws)));
                }
                ExprNode::Const(did, us) if unfold_delta => {
                    if let Some(decl) = self.env.decls.get(did) {
                        if let DeclKind::Def {
                            value,
                            is_opaque: false,
                            ..
                        } = &decl.kind
                        {
                            cur = subst_level_params(value, &us);
                            continue;
                        }
                    }
                    return Ok(cur);
                }
                ExprNode::App(_, _) => {
                    let mut spine_refs = Vec::new();
                    let head_ref = collect_app_spine(&cur, &mut spine_refs);
                    let head = head_ref.clone();
                    let args: Vec<Expr> = spine_refs.into_iter().cloned().collect();

                    // 1. Beta reduction
                    if let ExprNode::Lam(_, _) = head.as_ref() {
                        let mut body = head;
                        let mut i = 0;
                        while i < args.len() {
                            if let ExprNode::Lam(_, b) = body.as_ref() {
                                body = instantiate(b, &args[i]);
                                i += 1;
                            } else {
                                break;
                            }
                        }
                        cur = mk_app_spine(body, &args[i..]);
                        continue;
                    }

                    // 2. Reduce head if it's a reducible non-Const (e.g. Let/Proj/FVar).
                    // Use `unfold_delta = false` so projecting a typeclass field such as
                    // `Mul.mul Nat.instMul` -> `Nat.mul` stops at `Const(Nat.mul)` and lets
                    // `reduce_nat_app` accelerate the applied primitive before delta unfolding.
                    let whead = match head.as_ref() {
                        ExprNode::FVar(_) | ExprNode::Let(_, _, _) | ExprNode::Proj(_, _, _) => {
                            let wh = self.whnf_impl(&head, false)?;
                            if !Rc::ptr_eq(&wh, &head) && wh != head {
                                cur = mk_app_spine(wh, &args);
                                continue;
                            }
                            head
                        }
                        _ => head,
                    };

                    // 3. Const head reductions (Nat builtins, Recursor iota, Quot.lift, Delta)
                    if let ExprNode::Const(did, us) = whead.as_ref() {
                        let did = *did;
                        let decl = &self.env.decls[did];

                        if self.env.nat_succ_id == Some(did) {
                            let arg = self.whnf_impl(&args[0], true)?;
                            if let ExprNode::NatVal(n) = arg.as_ref() {
                                let next = n.add(&BigNat::from_u64(1), MAX_LIMBS_CAP).map_err(
                                    |reason| {
                                        decline(self.line_no, reason, "Nat.succ literal overflow")
                                    },
                                )?;
                                cur = mk_app_spine(Rc::new(ExprNode::NatVal(next)), &args[1..]);
                                continue;
                            }
                        }

                        if unfold_delta {
                            if let Some(r) = self.reduce_nat_app(&cur)? {
                                cur = r;
                                continue;
                            }
                        }

                        // Quot.lift reduction: Quot.lift α r β f h (Quot.mk α' r' a)
                        if let DeclKind::Quot(QuotKind::Lift) = decl.kind {
                            if args.len() >= 6 {
                                let wq = self.whnf_impl(&args[5], true)?;
                                let mut q_args = Vec::new();
                                let q_head = collect_app_spine(&wq, &mut q_args);
                                if let ExprNode::Const(qid, _) = q_head.as_ref() {
                                    if matches!(
                                        self.env.decls[*qid].kind,
                                        DeclKind::Quot(QuotKind::Ctor)
                                    ) && q_args.len() == 3
                                    {
                                        let f_a = Rc::new(ExprNode::App(
                                            args[3].clone(),
                                            q_args[2].clone(),
                                        ));
                                        cur = mk_app_spine(f_a, &args[6..]);
                                        continue;
                                    }
                                }
                            }
                        }

                        // Recursor iota reduction
                        if let DeclKind::Rec(rec) = &decl.kind {
                            let major_idx =
                                rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices;
                            if args.len() > major_idx {
                                let wmajor = self.whnf_impl(&args[major_idx], true)?;
                                if let Some(reduced) =
                                    self.try_reduce_rec(rec, us, &args, major_idx, &wmajor)?
                                {
                                    cur = reduced;
                                    continue;
                                }
                            }
                        }

                        // Delta reduction
                        if unfold_delta {
                            if let DeclKind::Def {
                                value,
                                is_opaque: false,
                                ..
                            } = &decl.kind
                            {
                                let body = subst_level_params(value, us);
                                cur = mk_app_spine(body, &args);
                                continue;
                            }
                        }
                    }

                    return Ok(cur);
                }
                _ => return Ok(cur),
            }
        }
    }

    fn try_reduce_rec(
        &mut self,
        rec: &RecInfo,
        us: &[Rc<Level>],
        args: &[Expr],
        major_idx: usize,
        wmajor: &Expr,
    ) -> Result<Option<Expr>, KernelErr> {
        // K-like reduction for subsingleton Prop inductives (e.g. Eq.rec)
        if rec.is_k && rec.rules.len() == 1 && rec.rules[0].nfields == 0 {
            let ctor = &self.env.decls[rec.rules[0].ctor_id];
            let mut ctor_ty = subst_level_params(&ctor.ty, &us[us.len() - ctor.nparams..]);
            for param in &args[..rec.num_params] {
                let w = self.whnf(&ctor_ty)?;
                let ExprNode::Pi(_, body) = w.as_ref() else {
                    return Err(reject(self.line_no, "K constructor parameter missing"));
                };
                ctor_ty = instantiate(body, param);
            }
            let mut result_args = Vec::new();
            collect_app_spine(&ctor_ty, &mut result_args);
            let prefix = rec.num_params + rec.num_motives + rec.num_minors;
            let mut matches = result_args.len() == rec.num_params + rec.num_indices;
            for (index, expected) in args[prefix..major_idx]
                .iter()
                .zip(result_args.iter().skip(rec.num_params))
            {
                matches = matches && self.def_eq(index, expected)?;
            }
            if matches {
                let rhs = subst_level_params(&rec.rules[0].rhs, us);
                let reduced = mk_app_spine(rhs, &args[..prefix]);
                return Ok(Some(mk_app_spine(reduced, &args[major_idx + 1..])));
            }
        }

        // String literal major premise: expand to the checked `String.ofList`
        // form and reduce to its constructor application first.
        if let ExprNode::StrVal(sv) = wmajor.as_ref() {
            let sv = sv.clone();
            let ex = self.str_expand(&sv)?;
            let wm = self.whnf(&ex)?;
            if matches!(wm.as_ref(), ExprNode::StrVal(_)) {
                return Ok(None);
            }
            return self.try_reduce_rec(rec, us, args, major_idx, &wm);
        }

        // Handle NatVal major premise for Nat.rec
        if Some(rec.ind_id) == self.env.nat_id {
            if let ExprNode::NatVal(n) = wmajor.as_ref() {
                let (target_ctor_id, field_opt) = if n.is_zero() {
                    (self.env.nat_zero_id, None)
                } else {
                    (
                        self.env.nat_succ_id,
                        Some(Rc::new(ExprNode::NatVal(
                            n.sub_trunc(&BigNat::from_u64(1)),
                        ))),
                    )
                };
                if let Some(cid) = target_ctor_id {
                    if let Some(rule) = rec.rules.iter().find(|r| r.ctor_id == cid) {
                        let mut rhs = subst_level_params(&rule.rhs, us);
                        let pmm = rec.num_params + rec.num_motives + rec.num_minors;
                        rhs = mk_app_spine(rhs, &args[..pmm]);
                        if let Some(f) = field_opt {
                            rhs = Rc::new(ExprNode::App(rhs, f));
                        }
                        rhs = mk_app_spine(rhs, &args[major_idx + 1..]);
                        return Ok(Some(rhs));
                    }
                }
            }
        }

        let mut c_args = Vec::new();
        let c_head = collect_app_spine(wmajor, &mut c_args);
        if let ExprNode::Const(cid, _) = c_head.as_ref() {
            if let Some(rule) = rec.rules.iter().find(|r| r.ctor_id == *cid) {
                let ctor_num_params = match &self.env.decls[*cid].kind {
                    DeclKind::Ctor(ci) => ci.num_params,
                    _ => rec.num_params,
                };
                if c_args.len() == ctor_num_params + rule.nfields {
                    let mut rhs = subst_level_params(&rule.rhs, us);
                    let pmm = rec.num_params + rec.num_motives + rec.num_minors;
                    rhs = mk_app_spine(rhs, &args[..pmm]);
                    let fields: Vec<Expr> = c_args[ctor_num_params..]
                        .iter()
                        .map(|&x| x.clone())
                        .collect();
                    rhs = mk_app_spine(rhs, &fields);
                    rhs = mk_app_spine(rhs, &args[major_idx + 1..]);
                    return Ok(Some(rhs));
                }
            }
        }

        // Structure eta-expansion for 1-constructor non-Prop structures (num_indices == 0):
        // expand `major` into `[Proj(ind_id, 0, major), ..., Proj(ind_id, nfields - 1, major)]`.
        if rec.rules.len() == 1 && rec.num_indices == 0 {
            if let DeclKind::Inductive(ind_info) = &self.env.decls[rec.ind_id].kind {
                if ind_info.is_structure && !ind_info.is_prop {
                    let rule = &rec.rules[0];
                    let mut rhs = subst_level_params(&rule.rhs, us);
                    let pmm = rec.num_params + rec.num_motives + rec.num_minors;
                    rhs = mk_app_spine(rhs, &args[..pmm]);
                    let fields: Vec<Expr> = (0..rule.nfields as u32)
                        .map(|idx| Rc::new(ExprNode::Proj(rec.ind_id, idx, wmajor.clone())))
                        .collect();
                    rhs = mk_app_spine(rhs, &fields);
                    rhs = mk_app_spine(rhs, &args[major_idx + 1..]);
                    return Ok(Some(rhs));
                }
            }
        }
        Ok(None)
    }

    pub fn ensure_sort(&mut self, e: &Expr) -> Result<Rc<Level>, KernelErr> {
        let w = self.whnf(e)?;
        match w.as_ref() {
            ExprNode::Sort(l) => Ok(l.clone()),
            _ => Err(reject(self.line_no, "expected a Sort (Type/Prop)")),
        }
    }

    pub fn is_prop(&mut self, ty: &Expr) -> Result<bool, KernelErr> {
        let sort_ty = self.infer_type(ty)?;
        let w = self.whnf(&sort_ty)?;
        match w.as_ref() {
            ExprNode::Sort(l) => Ok(l.is_zero()),
            _ => Ok(false),
        }
    }

    pub fn infer_type(&mut self, e: &Expr) -> Result<Expr, KernelErr> {
        let key = (self.context_id(), NodeKey(e.clone()));
        if let Some(result) = self.inferred.get(&key) {
            return Ok(result.clone());
        }
        self.infer_fuel = self.infer_fuel.checked_sub(1).ok_or_else(|| {
            decline(
                self.line_no,
                InconclusiveReason::StepBudgetExceeded,
                "type inference fuel exhausted",
            )
        })?;
        self.enter()?;
        let result = self.infer_type_core(e);
        self.leave();
        let result = result?;
        if self.inferred.len() >= MAX_CACHE_ENTRIES {
            self.inferred.clear();
        }
        self.inferred.insert(key, result.clone());
        Ok(result)
    }

    fn infer_type_core(&mut self, e: &Expr) -> Result<Expr, KernelErr> {
        match e.as_ref() {
            ExprNode::BVar(k) => Err(reject(
                self.line_no,
                format!("loose bound variable BVar({})", k),
            )),
            ExprNode::FVar(id) => self
                .lookup_local(*id)
                .map(|d| d.ty.clone())
                .ok_or_else(|| reject(self.line_no, format!("unknown local FVar({})", id))),
            ExprNode::Sort(l) => Ok(Rc::new(ExprNode::Sort(Level::succ(l.clone())))),
            ExprNode::Const(did, us) => {
                let decl =
                    self.env.decls.get(*did).ok_or_else(|| {
                        reject(self.line_no, format!("undeclared const id {}", did))
                    })?;
                if us.len() != decl.nparams {
                    return Err(reject(
                        self.line_no,
                        format!(
                            "constant '{}' applied to {} universe levels, expected {}",
                            decl.name,
                            us.len(),
                            decl.nparams
                        ),
                    ));
                }
                Ok(subst_level_params(&decl.ty, us))
            }
            ExprNode::App(f, a) => {
                let f_ty = self.infer_type(f)?;
                let wf_ty = self.whnf(&f_ty)?;
                let (dom, body) = match wf_ty.as_ref() {
                    ExprNode::Pi(d, b) => (d.clone(), b.clone()),
                    _ => {
                        return Err(reject(
                            self.line_no,
                            "application of non-function (expected Pi type)",
                        ))
                    }
                };
                let a_ty = self.infer_type(a)?;
                if !self.def_eq(&a_ty, &dom)? {
                    return Err(reject(
                        self.line_no,
                        "function argument type mismatch in App",
                    ));
                }
                Ok(instantiate(&body, a))
            }
            ExprNode::Lam(dom, body) => {
                let dom_ty = self.infer_type(dom)?;
                let _ = self.ensure_sort(&dom_ty)?;
                let fid = self.push_local(dom.clone(), None);
                let fvar = Rc::new(ExprNode::FVar(fid));
                let body_inst = instantiate(body, &fvar);
                let body_ty_res = self.infer_type(&body_inst);
                self.pop_local();
                let body_ty = body_ty_res?;
                Ok(Rc::new(ExprNode::Pi(
                    dom.clone(),
                    abstract_fvar(&body_ty, fid),
                )))
            }
            ExprNode::Pi(dom, body) => {
                let dom_sort = self.infer_type(dom)?;
                let u = self.ensure_sort(&dom_sort)?;
                let fid = self.push_local(dom.clone(), None);
                let fvar = Rc::new(ExprNode::FVar(fid));
                let body_inst = instantiate(body, &fvar);
                let body_sort = self
                    .infer_type(&body_inst)
                    .and_then(|ty| self.ensure_sort(&ty));
                self.pop_local();
                let v = body_sort?;
                Ok(Rc::new(ExprNode::Sort(Level::imax(u, v))))
            }
            ExprNode::Let(ty, val, body) => {
                let ty_ty = self.infer_type(ty)?;
                let _ = self.ensure_sort(&ty_ty)?;
                let val_ty = self.infer_type(val)?;
                if !self.def_eq(&val_ty, ty)? {
                    return Err(reject(self.line_no, "let-binding value type mismatch"));
                }
                let fid = self.push_local(ty.clone(), Some(val.clone()));
                let fvar = Rc::new(ExprNode::FVar(fid));
                let body_inst = instantiate(body, &fvar);
                let body_ty_res = self.infer_type(&body_inst);
                self.pop_local();
                let body_ty = body_ty_res?;
                Ok(subst_fvar(&body_ty, fid, val))
            }
            ExprNode::Proj(ind_id, idx, s) => {
                let ind_decl =
                    self.env.decls.get(*ind_id).ok_or_else(|| {
                        reject(self.line_no, "projection on undeclared inductive")
                    })?;
                let ind_info = match &ind_decl.kind {
                    DeclKind::Inductive(info) => info.clone(),
                    _ => {
                        return Err(reject(
                            self.line_no,
                            "projection target is not an inductive",
                        ))
                    }
                };
                if !ind_info.is_structure || ind_info.num_indices > 0 {
                    return Err(reject(
                        self.line_no,
                        "projection on non-structure or indexed inductive",
                    ));
                }
                let ctor_id = ind_info.ctors[0];
                let ctor_decl = &self.env.decls[ctor_id];
                let ctor_info = match &ctor_decl.kind {
                    DeclKind::Ctor(ci) => ci.clone(),
                    _ => return Err(reject(self.line_no, "invalid constructor in projection")),
                };
                if (*idx as usize) >= ctor_info.num_fields {
                    return Err(reject(self.line_no, "projection index out of bounds"));
                }

                let s_ty = self.infer_type(s)?;
                let ws_ty = self.whnf(&s_ty)?;
                let mut s_args_ref = Vec::new();
                let s_head = collect_app_spine(&ws_ty, &mut s_args_ref);
                let (s_did, s_us) = match s_head.as_ref() {
                    ExprNode::Const(d, us) if *d == *ind_id => (*d, us.clone()),
                    _ => {
                        return Err(reject(
                            self.line_no,
                            "projected expression does not have inductive type",
                        ))
                    }
                };
                let _ = s_did;
                if s_us.len() != ind_decl.nparams {
                    return Err(reject(
                        self.line_no,
                        "projected struct universe level arity mismatch",
                    ));
                }
                if s_args_ref.len() != ind_info.num_params {
                    return Err(reject(self.line_no, "projected struct parameter arity mismatch"));
                }
                let s_args: Vec<Expr> = s_args_ref.into_iter().cloned().collect();

                let mut c_ty = subst_level_params(&ctor_decl.ty, &s_us);
                // Peel parameters
                for s_arg in s_args.iter().take(ind_info.num_params) {
                    let wc = self.whnf(&c_ty)?;
                    match wc.as_ref() {
                        ExprNode::Pi(_, body) => {
                            c_ty = instantiate(body, s_arg);
                        }
                        _ => {
                            return Err(reject(self.line_no, "malformed constructor type in proj"))
                        }
                    }
                }
                // Peel fields 0..idx
                for f_idx in 0..(*idx as usize) {
                    let wc = self.whnf(&c_ty)?;
                    match wc.as_ref() {
                        ExprNode::Pi(_, body) => {
                            let prev_proj =
                                Rc::new(ExprNode::Proj(*ind_id, f_idx as u32, s.clone()));
                            c_ty = instantiate(body, &prev_proj);
                        }
                        _ => {
                            return Err(reject(self.line_no, "malformed constructor field in proj"))
                        }
                    }
                }
                let wc = self.whnf(&c_ty)?;
                let field_ty = match wc.as_ref() {
                    ExprNode::Pi(dom, _) => dom.clone(),
                    _ => return Err(reject(self.line_no, "missing field binder in proj")),
                };

                // Lean 4 Prop-struct projection rule:
                // Cannot project a non-Prop field out of a Prop inductive!
                if self.is_prop(&ws_ty)? && !self.is_prop(&field_ty)? {
                    return Err(reject(
                        self.line_no,
                        "invalid projection: cannot project non-Prop field from Prop inductive",
                    ));
                }

                Ok(field_ty)
            }
            ExprNode::StrVal(_) => {
                let prims = self.str_prims()?;
                Ok(Rc::new(ExprNode::Const(prims.string, Vec::new())))
            }
            ExprNode::NatVal(_) => {
                let nat_id = self.env.nat_id.ok_or_else(|| {
                    decline(
                        self.line_no,
                        InconclusiveReason::Unsupported,
                        "natVal used without Nat declared in environment",
                    )
                })?;
                Ok(Rc::new(ExprNode::Const(nat_id, Vec::new())))
            }
        }
    }

    pub fn def_eq(&mut self, t1: &Expr, t2: &Expr) -> Result<bool, KernelErr> {
        if Rc::ptr_eq(t1, t2) {
            return Ok(true);
        }
        let key = (self.context_id(), NodeKey(t1.clone()), NodeKey(t2.clone()));
        if let Some(result) = self.equal.get(&key) {
            return Ok(*result);
        }
        self.enter()?;
        let result = self.def_eq_core(t1, t2);
        self.leave();
        let result = result?;
        if self.equal.len() >= MAX_CACHE_ENTRIES {
            self.equal.clear();
        }
        self.equal.insert(key, result);
        Ok(result)
    }

    fn def_eq_core(&mut self, t1: &Expr, t2: &Expr) -> Result<bool, KernelErr> {
        if self.def_eq_fuel == 0 {
            return Err(decline(
                self.line_no,
                InconclusiveReason::StepBudgetExceeded,
                "definitional equality fuel exhausted",
            ));
        }
        self.def_eq_fuel -= 1;

        if Rc::ptr_eq(t1, t2) || t1 == t2 {
            return Ok(true);
        }

        // Congruence on a shared head often discharges indexed types before
        // reduction needs to inspect a recursor's major premise.
        if let (ExprNode::App(f, x), ExprNode::App(g, y)) = (t1.as_ref(), t2.as_ref()) {
            if f == g && self.def_eq(x, y)? {
                return Ok(true);
            }
        }

        let mut a = self.whnf_core(t1)?;
        let mut b = self.whnf_core(t2)?;

        loop {
            if Rc::ptr_eq(&a, &b) || a == b {
                return Ok(true);
            }

            if self.try_structural_or_eta_eq(&a, &b)? {
                return Ok(true);
            }

            // GMP-style literal arithmetic on verified `Nat.*` primitives.
            if let Some(r) = self.reduce_nat_app(&a)? {
                a = self.whnf_core(&r)?;
                continue;
            }
            if let Some(r) = self.reduce_nat_app(&b)? {
                b = self.whnf_core(&r)?;
                continue;
            }

            // Lazy delta unfolding by height
            let h1 = self.delta_height(&a);
            let h2 = self.delta_height(&b);
            match (h1, h2) {
                (None, None) => {
                    if matches!(a.as_ref(), ExprNode::Sort(_) | ExprNode::Pi(_, _)) {
                        return Ok(false);
                    }
                    let ty = self.infer_type(&a)?;
                    if !self.is_prop(&ty)? {
                        return Ok(false);
                    }
                    let other_ty = self.infer_type(&b)?;
                    return self.def_eq(&ty, &other_ty);
                }
                (Some(ha), Some(hb)) => {
                    if ha >= hb {
                        a = self.unfold_delta_once(&a)?;
                        a = self.whnf_core(&a)?;
                    }
                    if hb >= ha {
                        b = self.unfold_delta_once(&b)?;
                        b = self.whnf_core(&b)?;
                    }
                }
                (Some(_), None) => {
                    a = self.unfold_delta_once(&a)?;
                    a = self.whnf_core(&a)?;
                }
                (None, Some(_)) => {
                    b = self.unfold_delta_once(&b)?;
                    b = self.whnf_core(&b)?;
                }
            }
        }
    }

    fn delta_height(&self, e: &Expr) -> Option<u32> {
        let mut cur = e;
        while let ExprNode::App(f, _) = cur.as_ref() {
            cur = f;
        }
        if let ExprNode::Const(did, _) = cur.as_ref() {
            if let Some(decl) = self.env.decls.get(*did) {
                if let DeclKind::Def {
                    height,
                    is_opaque: false,
                    ..
                } = decl.kind
                {
                    return Some(height);
                }
            }
        }
        None
    }

    fn unfold_delta_once(&self, e: &Expr) -> Result<Expr, KernelErr> {
        let mut args = Vec::new();
        let head = collect_app_spine(e, &mut args);
        if let ExprNode::Const(did, us) = head.as_ref() {
            if let DeclKind::Def {
                value,
                is_opaque: false,
                ..
            } = &self.env.decls[*did].kind
            {
                let body = subst_level_params(value, us);
                let owned_args: Vec<Expr> = args.into_iter().cloned().collect();
                return Ok(mk_app_spine(body, &owned_args));
            }
        }
        Ok(e.clone())
    }

    fn try_structural_or_eta_eq(&mut self, a: &Expr, b: &Expr) -> Result<bool, KernelErr> {
        match (a.as_ref(), b.as_ref()) {
            (ExprNode::Sort(l1), ExprNode::Sort(l2)) => {
                level_eq(l1, l2, &mut self.level_fuel, self.line_no)
            }
            (ExprNode::NatVal(n1), ExprNode::NatVal(n2)) => Ok(n1 == n2),
            (ExprNode::StrVal(s1), ExprNode::StrVal(s2)) => Ok(s1 == s2),
            (ExprNode::StrVal(sv), _) => self.str_val_eq(sv, b),
            (_, ExprNode::StrVal(sv)) => self.str_val_eq(sv, a),
            (ExprNode::NatVal(n), _) => self.nat_val_eq(n, b),
            (_, ExprNode::NatVal(n)) => self.nat_val_eq(n, a),
            (ExprNode::FVar(i1), ExprNode::FVar(i2)) => Ok(i1 == i2),
            (ExprNode::Const(d1, u1), ExprNode::Const(d2, u2))
                if d1 == d2 && u1.len() == u2.len() =>
            {
                for (l1, l2) in u1.iter().zip(u2.iter()) {
                    if !level_eq(l1, l2, &mut self.level_fuel, self.line_no)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (ExprNode::App(f1, a1), ExprNode::App(f2, a2)) => {
                if f1 == f2 {
                    return self.def_eq(a1, a2);
                }
                let mut left = Vec::new();
                let mut right = Vec::new();
                let h1 = collect_app_spine(a, &mut left);
                let h2 = collect_app_spine(b, &mut right);
                if left.len() == right.len()
                    && (h1 == h2
                        || (self.delta_height(h1).is_none()
                            && self.delta_height(h2).is_none()
                            && self.def_eq(h1, h2)?))
                {
                    for (x, y) in left.iter().zip(right) {
                        if !self.def_eq(x, y)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                Ok(false)
            }
            (ExprNode::Lam(d1, b1), ExprNode::Lam(d2, b2)) => {
                if !self.def_eq(d1, d2)? {
                    return Ok(false);
                }
                let fid = self.push_local(d1.clone(), None);
                let fvar = Rc::new(ExprNode::FVar(fid));
                let res = self.def_eq(&instantiate(b1, &fvar), &instantiate(b2, &fvar));
                self.pop_local();
                res
            }
            (ExprNode::Pi(d1, b1), ExprNode::Pi(d2, b2)) => {
                if !self.def_eq(d1, d2)? {
                    return Ok(false);
                }
                let fid = self.push_local(d1.clone(), None);
                let fvar = Rc::new(ExprNode::FVar(fid));
                let res = self.def_eq(&instantiate(b1, &fvar), &instantiate(b2, &fvar));
                self.pop_local();
                res
            }
            (ExprNode::Proj(i1, x1, s1), ExprNode::Proj(i2, x2, s2)) if i1 == i2 && x1 == x2 => {
                self.def_eq(s1, s2)
            }
            // Function Eta
            (ExprNode::Lam(dom, body), _) => {
                if !self.eta_domain_matches(dom, b)? {
                    return Ok(false);
                }
                let fid = self.push_local(dom.clone(), None);
                let fvar = Rc::new(ExprNode::FVar(fid));
                let rhs = Rc::new(ExprNode::App(b.clone(), fvar.clone()));
                let res = self.def_eq(&instantiate(body, &fvar), &rhs);
                self.pop_local();
                res
            }
            (_, ExprNode::Lam(dom, body)) => {
                if !self.eta_domain_matches(dom, a)? {
                    return Ok(false);
                }
                let fid = self.push_local(dom.clone(), None);
                let fvar = Rc::new(ExprNode::FVar(fid));
                let lhs = Rc::new(ExprNode::App(a.clone(), fvar.clone()));
                let res = self.def_eq(&lhs, &instantiate(body, &fvar));
                self.pop_local();
                res
            }
            _ => {
                // Structure Eta (1-ctor non-Prop inductive)
                Ok(self.try_struct_eta(a, b)? || self.try_struct_eta(b, a)?)
            }
        }
    }

    fn eta_domain_matches(&mut self, dom: &Expr, function: &Expr) -> Result<bool, KernelErr> {
        let ty = self.infer_type(function)?;
        let ty = self.whnf(&ty)?;
        match ty.as_ref() {
            ExprNode::Pi(other, _) => self.def_eq(dom, other),
            _ => Ok(false),
        }
    }

    fn nat_lit(&mut self, e: &Expr) -> Result<Option<BigNat>, KernelErr> {
        let mut cur = e.clone();
        loop {
            let w = self.whnf_core(&cur)?;
            match w.as_ref() {
                ExprNode::NatVal(n) => return Ok(Some(n.clone())),
                ExprNode::Const(d, _) if Some(*d) == self.env.nat_zero_id => {
                    return Ok(Some(BigNat::zero()));
                }
                ExprNode::Const(d, us) => {
                    if self.env.nat_ops.contains_key(d) {
                        return Ok(None);
                    }
                    if let Some(DeclKind::Def {
                        value,
                        is_opaque: false,
                        ..
                    }) = self.env.decls.get(*d).map(|decl| &decl.kind)
                    {
                        cur = subst_level_params(value, us);
                        continue;
                    }
                    return Ok(None);
                }
                ExprNode::App(_, _) => {
                    let mut args = Vec::new();
                    let head = collect_app_spine(&w, &mut args);
                    let ExprNode::Const(did, us) = head.as_ref() else {
                        return Ok(None);
                    };
                    if self.env.nat_succ_id == Some(*did) && args.len() == 1 {
                        let Some(n) = self.nat_lit(args[0])? else {
                            return Ok(None);
                        };
                        let next = n.add(&BigNat::from_u64(1), MAX_LIMBS_CAP).map_err(|reason| {
                            decline(self.line_no, reason, "Nat.succ literal overflow")
                        })?;
                        return Ok(Some(next));
                    }
                    if self.env.nat_ops.contains_key(did) {
                        let Some(r) = self.reduce_nat_app(&w)? else {
                            return Ok(None);
                        };
                        cur = r;
                        continue;
                    }
                    if let Some(DeclKind::Def {
                        value,
                        is_opaque: false,
                        ..
                    }) = self.env.decls.get(*did).map(|decl| &decl.kind)
                    {
                        let body = subst_level_params(value, us);
                        let owned_args: Vec<Expr> = args.into_iter().cloned().collect();
                        cur = mk_app_spine(body, &owned_args);
                        continue;
                    }
                    return Ok(None);
                }
                _ => return Ok(None),
            }
        }
    }

    /// Reduce `Nat.op lit lit` for a digest-verified primitive to a literal
    /// (or `Bool.true`/`Bool.false`). Returns `None` when not applicable.
    fn reduce_nat_app(&mut self, e: &Expr) -> Result<Option<Expr>, KernelErr> {
        if self.env.nat_ops.is_empty() {
            return Ok(None);
        }
        let mut args = Vec::new();
        let head = collect_app_spine(e, &mut args);
        let ExprNode::Const(did, _) = head.as_ref() else {
            return Ok(None);
        };
        let Some(&op) = self.env.nat_ops.get(did) else {
            return Ok(None);
        };
        if args.len() != op.arity() {
            return Ok(None);
        }
        let args: Vec<Expr> = args.into_iter().cloned().collect();
        let Some(x) = self.nat_lit(&args[0])? else {
            return Ok(None);
        };
        let y = if op.arity() == 2 {
            match self.nat_lit(&args[1])? {
                Some(y) => y,
                None => return Ok(None),
            }
        } else {
            BigNat::zero()
        };
        let ln = self.line_no;
        let over = |reason| decline(ln, reason, "Nat literal arithmetic exceeds limb budget");
        let lit = |n: BigNat| Some(Rc::new(ExprNode::NatVal(n)));
        const MAX_SHIFT_POW: u64 = 1 << 24;
        let out: Option<Expr> = match op {
            NatOp::Add => lit(x.add(&y, MAX_LIMBS_CAP).map_err(over)?),
            NatOp::Sub => lit(x.sub_trunc(&y)),
            NatOp::Mul => lit(x.mul(&y, MAX_LIMBS_CAP).map_err(over)?),
            NatOp::Div => {
                if y.is_zero() {
                    lit(BigNat::zero())
                } else {
                    lit(x.div_rem(&y, MAX_LIMBS_CAP).map_err(over)?.0)
                }
            }
            NatOp::Mod => {
                if y.is_zero() {
                    lit(x)
                } else {
                    lit(x.div_rem(&y, MAX_LIMBS_CAP).map_err(over)?.1)
                }
            }
            NatOp::Gcd => lit(x.gcd(&y, MAX_LIMBS_CAP).map_err(over)?),
            NatOp::Land => lit(x.bit_and(&y)),
            NatOp::Lor => lit(x.bit_or(&y)),
            NatOp::Xor => lit(x.bit_xor(&y)),
            NatOp::Beq | NatOp::Ble => {
                let ord = x.cmp_nat(&y);
                let truth = if op == NatOp::Beq {
                    ord == std::cmp::Ordering::Equal
                } else {
                    ord != std::cmp::Ordering::Greater
                };
                let name = if truth { "Bool.true" } else { "Bool.false" };
                match self.env.name_to_id.get(name) {
                    Some(&id) if matches!(self.env.decls[id].kind, DeclKind::Ctor(_)) => {
                        Some(Rc::new(ExprNode::Const(id, Vec::new())))
                    }
                    _ => None,
                }
            }
            NatOp::Shl => match y.to_u64() {
                Some(b) if b <= MAX_SHIFT_POW => {
                    if x.is_zero() {
                        lit(x)
                    } else {
                        lit(x.shl(b as u32, MAX_LIMBS_CAP).map_err(over)?)
                    }
                }
                _ => None,
            },
            NatOp::Shr => match y.to_u64() {
                Some(b) if b <= u64::from(u32::MAX) => lit(x.shr(b as u32)),
                _ => lit(BigNat::zero()),
            },
            NatOp::Pow => match y.to_u64() {
                Some(b) if b <= MAX_SHIFT_POW => lit(x.pow(&y, MAX_LIMBS_CAP).map_err(over)?),
                _ => None,
            },
            NatOp::Log2 => {
                if x.is_zero() {
                    lit(x)
                } else {
                    lit(BigNat::from_u64(u64::from(x.bit_len()) - 1))
                }
            }
        };
        Ok(out)
    }

    /// `strVal` vs a non-literal term: only a constructor application can be
    /// definitionally equal without further delta unfolding (the lazy-delta
    /// loop unfolds anything else and retries).
    fn str_val_eq(&mut self, sv: &Rc<str>, other: &Expr) -> Result<bool, KernelErr> {
        let mut oargs = Vec::new();
        let ohead = collect_app_spine(other, &mut oargs);
        let is_ctor = match ohead.as_ref() {
            ExprNode::Const(d, _) => matches!(self.env.decls[*d].kind, DeclKind::Ctor(_)),
            _ => false,
        };
        if !is_ctor {
            return Ok(false);
        }
        let ex = self.str_expand(sv)?;
        let wex = self.whnf(&ex)?;
        if matches!(wex.as_ref(), ExprNode::StrVal(_)) {
            return Ok(false);
        }
        self.def_eq(&wex, other)
    }

    /// Validate (once per checker) every declaration a string literal
    /// depends on. Fail-closed: never synthesizes unchecked constants.
    fn str_prims(&mut self) -> Result<StrPrims, KernelErr> {
        if let Some(p) = &self.str_prims {
            return Ok(p.clone());
        }
        if !self.env.str_lit {
            return Err(decline(
                self.line_no,
                InconclusiveReason::Unsupported,
                "string literal used without --enable-str-lit",
            ));
        }
        let ln = self.line_no;
        let miss = |what: &str| {
            reject(ln, format!("string literal requires verified declaration '{}'", what))
        };
        let lookup = |name: &str| -> Result<usize, KernelErr> {
            self.env.name_to_id.get(name).copied().ok_or_else(|| miss(name))
        };
        let string = lookup("String")?;
        let char_id = lookup("Char")?;
        let list = lookup("List")?;
        let nil = lookup("List.nil")?;
        let cons = lookup("List.cons")?;
        let of_nat = lookup("Char.ofNat")?;
        let of_list = lookup("String.ofList")?;
        let nat = self.env.nat_id.ok_or_else(|| miss("Nat"))?;
        let ty1 = sort(Level::succ(Level::zero()));
        let p0 = Rc::new(Level::Param(0));
        let tu = sort(Level::succ(p0.clone()));
        let d = &self.env.decls;
        let is_ind = |id: usize| matches!(d[id].kind, DeclKind::Inductive(_));
        let bad = |what: &str| reject(ln, format!("malformed '{}' for string literal support", what));
        let c_string = constant(string, &[]);
        let c_char = constant(char_id, &[]);
        let list_of = |arg: Expr| Rc::new(ExprNode::App(constant(list, std::slice::from_ref(&p0)), arg));
        if !is_ind(string) || d[string].ty != ty1 {
            return Err(bad("String"));
        }
        if !is_ind(char_id) || d[char_id].ty != ty1 {
            return Err(bad("Char"));
        }
        if !is_ind(list) || d[list].nparams != 1 || d[list].ty != pi(tu.clone(), tu.clone()) {
            return Err(bad("List"));
        }
        let nil_ok = matches!(&d[nil].kind, DeclKind::Ctor(ci) if ci.ind_id == list)
            && d[nil].ty == pi(tu.clone(), list_of(bv(0)));
        if !nil_ok {
            return Err(bad("List.nil"));
        }
        let cons_ok = matches!(&d[cons].kind, DeclKind::Ctor(ci) if ci.ind_id == list)
            && d[cons].ty
                == pi(tu.clone(), pi(bv(0), pi(list_of(bv(1)), list_of(bv(2)))));
        if !cons_ok {
            return Err(bad("List.cons"));
        }
        let of_nat_ok = matches!(d[of_nat].kind, DeclKind::Def { .. })
            && d[of_nat].nparams == 0
            && d[of_nat].ty == pi(constant(nat, &[]), c_char.clone());
        if !of_nat_ok {
            return Err(bad("Char.ofNat"));
        }
        let of_list_ok = matches!(d[of_list].kind, DeclKind::Def { .. })
            && d[of_list].nparams == 0
            && d[of_list].ty
                == pi(
                    Rc::new(ExprNode::App(constant(list, &[Level::zero()]), c_char)),
                    c_string,
                );
        if !of_list_ok {
            return Err(bad("String.ofList"));
        }
        let p = StrPrims {
            string,
            char_id,
            nil,
            cons,
            of_nat,
            of_list,
        };
        self.str_prims = Some(p.clone());
        Ok(p)
    }

    /// `String.ofList [Char.ofNat c0, ...]` (Lean 4.37 string literal form).
    fn str_expand(&mut self, s: &str) -> Result<Expr, KernelErr> {
        let p = self.str_prims()?;
        let zero = [Level::zero()];
        let c_char = constant(p.char_id, &[]);
        let mut list = Rc::new(ExprNode::App(constant(p.nil, &zero), c_char.clone()));
        for ch in s.chars().rev() {
            let n = Rc::new(ExprNode::NatVal(BigNat::from_u64(ch as u64)));
            let c = Rc::new(ExprNode::App(constant(p.of_nat, &[]), n));
            let cons = Rc::new(ExprNode::App(
                Rc::new(ExprNode::App(constant(p.cons, &zero), c_char.clone())),
                c,
            ));
            list = Rc::new(ExprNode::App(cons, list));
        }
        Ok(Rc::new(ExprNode::App(constant(p.of_list, &[]), list)))
    }

    fn nat_val_eq(&mut self, n: &BigNat, other: &Expr) -> Result<bool, KernelErr> {
        if n.is_zero() {
            if let ExprNode::Const(did, _) = other.as_ref() {
                if Some(*did) == self.env.nat_zero_id {
                    return Ok(true);
                }
            }
        } else if let ExprNode::App(f, arg) = other.as_ref() {
            if let ExprNode::Const(did, _) = f.as_ref() {
                if Some(*did) == self.env.nat_succ_id {
                    let pred = n.sub_trunc(&BigNat::from_u64(1));
                    return self.def_eq(&Rc::new(ExprNode::NatVal(pred)), arg);
                }
            }
        }
        Ok(false)
    }

    fn try_struct_eta(&mut self, ctor_app: &Expr, other: &Expr) -> Result<bool, KernelErr> {
        let mut c_args = Vec::new();
        let c_head = collect_app_spine(ctor_app, &mut c_args);
        let cid = match c_head.as_ref() {
            ExprNode::Const(d, _) => *d,
            _ => return Ok(false),
        };
        let ci = match &self.env.decls[cid].kind {
            DeclKind::Ctor(ci) => ci.clone(),
            _ => return Ok(false),
        };
        let ind_info = match &self.env.decls[ci.ind_id].kind {
            DeclKind::Inductive(info) => info.clone(),
            _ => return Ok(false),
        };
        if ind_info.is_prop || !ind_info.is_structure {
            return Ok(false);
        }
        if c_args.len() != ci.num_params + ci.num_fields {
            return Ok(false);
        }
        let o_ty = self.infer_type(other)?;
        let c_ty = self.infer_type(ctor_app)?;
        if !self.def_eq(&c_ty, &o_ty)? {
            return Ok(false);
        }
        for i in 0..ci.num_fields {
            let proj = Rc::new(ExprNode::Proj(ci.ind_id, i as u32, other.clone()));
            if !self.def_eq(c_args[ci.num_params + i], &proj)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

// ============================================================================
// Declaration Verification
// ============================================================================

// Primitive signatures below use zero-based de Bruijn indices, as in the
// export. Check both the signature and the inductive it refers to before
// granting a primitive any equality, reduction, or axiom privilege.
fn bv(i: u32) -> Expr {
    Rc::new(ExprNode::BVar(i))
}
fn sort(u: Rc<Level>) -> Expr {
    Rc::new(ExprNode::Sort(u))
}
fn prop() -> Expr {
    sort(Level::zero())
}
fn pi(dom: Expr, body: Expr) -> Expr {
    Rc::new(ExprNode::Pi(dom, body))
}
fn constant(id: usize, us: &[Rc<Level>]) -> Expr {
    Rc::new(ExprNode::Const(id, us.to_vec()))
}

fn lookup(env: &KernelEnv, name: &str, line: usize) -> Result<usize, KernelErr> {
    env.name_to_id
        .get(name)
        .copied()
        .ok_or_else(|| reject(line, format!("primitive requires '{name}'")))
}

fn check_family(
    env: &KernelEnv,
    id: usize,
    ty: Expr,
    nlevels: usize,
    params: usize,
    ctor_ty: Expr,
    line: usize,
) -> Result<(), KernelErr> {
    let decl = &env.decls[id];
    if let DeclKind::Inductive(info) = &decl.kind {
        if decl.nparams == nlevels
            && decl.ty == ty
            && info.num_params == params
            && info.ctors.len() == 1
            && env.decls[info.ctors[0]].ty == ctor_ty
        {
            return Ok(());
        }
    }
    Err(reject(
        line,
        format!("unexpected inductive signature for '{}'", decl.name),
    ))
}

fn equality(env: &KernelEnv, level: Rc<Level>, line: usize) -> Result<Expr, KernelErr> {
    let id = lookup(env, "Eq", line)?;
    let u = Level::param(0);
    let refl = mk_app_spine(
        constant(id, std::slice::from_ref(&u)),
        &[bv(1), bv(0), bv(0)],
    );
    check_family(
        env,
        id,
        pi(sort(u.clone()), pi(bv(0), pi(bv(1), prop()))),
        1,
        2,
        pi(sort(u), pi(bv(0), refl)),
        line,
    )?;
    Ok(constant(id, &[level]))
}

fn quotient(env: &KernelEnv, kind: QuotKind, line: usize) -> Result<Expr, KernelErr> {
    let name = if kind == QuotKind::Type {
        "Quot"
    } else {
        "Quot.mk"
    };
    let id = lookup(env, name, line)?;
    if !matches!(env.decls[id].kind, DeclKind::Quot(k) if k == kind) {
        return Err(reject(
            line,
            format!("'{name}' must be a quotient primitive"),
        ));
    }
    Ok(constant(id, &[Level::param(0)]))
}

fn axiom_signature(env: &KernelEnv, name: &str, line: usize) -> Result<(usize, Expr), KernelErr> {
    let u = Level::param(0);
    match name {
        "propext" => {
            let iff = lookup(env, "Iff", line)?;
            let applied = |a, b| mk_app_spine(constant(iff, &[]), &[bv(a), bv(b)]);
            check_family(
                env,
                iff,
                pi(prop(), pi(prop(), prop())),
                0,
                2,
                pi(
                    prop(),
                    pi(
                        prop(),
                        pi(pi(bv(1), bv(1)), pi(pi(bv(1), bv(3)), applied(3, 2))),
                    ),
                ),
                line,
            )?;
            let eq = equality(env, Level::succ(Level::zero()), line)?;
            Ok((
                0,
                pi(
                    prop(),
                    pi(
                        prop(),
                        pi(applied(1, 0), mk_app_spine(eq, &[prop(), bv(2), bv(1)])),
                    ),
                ),
            ))
        }
        "Classical.choice" => {
            let id = lookup(env, "Nonempty", line)?;
            let ne = constant(id, std::slice::from_ref(&u));
            check_family(
                env,
                id,
                pi(sort(u.clone()), prop()),
                1,
                1,
                pi(
                    sort(u.clone()),
                    pi(bv(0), mk_app_spine(ne.clone(), &[bv(1)])),
                ),
                line,
            )?;
            Ok((1, pi(sort(u), pi(mk_app_spine(ne, &[bv(0)]), bv(1)))))
        }
        "Quot.sound" => {
            let q = mk_app_spine(quotient(env, QuotKind::Type, line)?, &[bv(4), bv(3)]);
            let mk = mk_app_spine(quotient(env, QuotKind::Ctor, line)?, &[bv(4), bv(3)]);
            let conclusion = mk_app_spine(
                equality(env, u.clone(), line)?,
                &[
                    q,
                    mk_app_spine(mk.clone(), &[bv(2)]),
                    mk_app_spine(mk, &[bv(1)]),
                ],
            );
            let rel = pi(bv(0), pi(bv(1), prop()));
            let premise = mk_app_spine(bv(2), &[bv(1), bv(0)]);
            Ok((
                1,
                pi(
                    sort(u),
                    pi(rel, pi(bv(1), pi(bv(2), pi(premise, conclusion)))),
                ),
            ))
        }
        _ => unreachable!(),
    }
}

pub fn verify_axiom(
    env: &mut KernelEnv,
    name: String,
    nparams: usize,
    ty: Expr,
    line_no: usize,
) -> Result<usize, KernelErr> {
    if has_loose_bvars(&ty, 0) {
        return Err(reject(line_no, "axiom type has loose bound variables"));
    }
    if is_forbidden_axiom(&name) {
        return Err(KernelErr::Reject(
            RejectReason::ForbiddenAxiom,
            line_no,
            format!("forbidden axiom '{}'", name),
        ));
    }
    let mut chk = Checker::new(env, line_no);
    let sort_ty = chk.infer_type(&ty)?;
    let _ = chk.ensure_sort(&sort_ty)?;

    let is_std = STD_AXIOMS.contains(&name.as_str());
    if is_std {
        let (arity, signature) = axiom_signature(env, &name, line_no)?;
        if arity != nparams || signature != ty {
            return Err(reject(
                line_no,
                format!("incorrect signature for standard axiom '{name}'"),
            ));
        }
    } else {
        env.non_std_axioms.push(name.clone());
    }
    Ok(env.add_decl(Decl {
        name,
        nparams,
        ty,
        kind: DeclKind::Axiom,
    }))
}

pub struct PendingDef {
    pub name: String,
    pub nparams: usize,
    pub ty: Expr,
    pub value: Expr,
    pub is_thm: bool,
    pub height: u32,
    pub is_opaque: bool,
}

pub fn verify_def_or_thm(
    env: &mut KernelEnv,
    def: PendingDef,
    line_no: usize,
) -> Result<usize, KernelErr> {
    if has_loose_bvars(&def.ty, 0) || has_loose_bvars(&def.value, 0) {
        return Err(reject(line_no, "declaration has loose bound variables"));
    }
    let mut chk = Checker::new(env, line_no);
    let ty_sort_expr = chk.infer_type(&def.ty)?;
    let ty_level = chk.ensure_sort(&ty_sort_expr)?;
    if def.is_thm && !ty_level.is_zero() {
        return Err(reject(
            line_no,
            format!("theorem '{}' type is not in Prop (Sort 0)", def.name),
        ));
    }
    let val_ty = chk.infer_type(&def.value)?;
    if !chk.def_eq(&val_ty, &def.ty)? {
        return Err(reject(
            line_no,
            format!(
                "definition/theorem '{}' value type does not match declared type",
                def.name
            ),
        ));
    }
    let kind = if def.is_thm {
        DeclKind::Thm
    } else {
        DeclKind::Def {
            value: def.value,
            height: def.height,
            is_opaque: def.is_opaque,
        }
    };
    let is_def = !def.is_thm;
    let id = env.add_decl(Decl {
        name: def.name,
        nparams: def.nparams,
        ty: def.ty,
        kind,
    });
    if is_def {
        env.note_possible_nat_prim(id);
    }
    Ok(id)
}

pub struct PendingCtor {
    pub name: String,
    pub ty: Expr,
    pub num_fields: usize,
}

pub struct PendingRecRule {
    pub ctor_name: String,
    pub nfields: usize,
    pub rhs: Expr,
}

pub struct PendingRec {
    pub name: String,
    pub nparams: usize,
    pub ty: Expr,
    pub num_indices: Option<usize>,
    pub num_motives: usize,
    pub num_minors: usize,
    pub is_k: bool,
    pub rules: Vec<PendingRecRule>,
}

pub struct PendingIndType {
    pub name: String,
    pub nparams: usize,
    pub ty: Expr,
    pub num_params: usize,
    pub num_indices: usize,
    pub allows_large_elim: bool,
    pub ctors: Vec<PendingCtor>,
}

pub struct PendingMutualInductive {
    pub types: Vec<PendingIndType>,
    pub recs: Vec<PendingRec>,
}

pub struct VerifiedInductiveGroup {
    pub ind_ids: Vec<usize>,
    pub ctor_ids: Vec<usize>,
    pub rec_ids: Vec<usize>,
}

#[derive(Clone)]
struct AuxNestedType {
    container_id: usize,
    container_us: Vec<Rc<Level>>,
    closed_params: Vec<Expr>,
    num_indices: usize,
}

#[derive(Clone)]
struct AuxInst {
    container_id: usize,
    c_us: Vec<Rc<Level>>,
    c_params: Vec<Expr>,
    num_indices: usize,
    family_at_params: Expr,
}

fn has_fvars(e: &Expr) -> bool {
    match e.as_ref() {
        ExprNode::FVar(_) => true,
        ExprNode::BVar(_) | ExprNode::Sort(_) | ExprNode::Const(_, _) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => {
            false
        }
        ExprNode::App(f, a) => has_fvars(f) || has_fvars(a),
        ExprNode::Lam(t, b) | ExprNode::Pi(t, b) => has_fvars(t) || has_fvars(b),
        ExprNode::Let(t, v, b) => has_fvars(t) || has_fvars(v) || has_fvars(b),
        ExprNode::Proj(_, _, s) => has_fvars(s),
    }
}

fn instantiate_aux(
    aux: &AuxNestedType,
    ind_levels: &[Rc<Level>],
    params: &[Expr],
    line_no: usize,
) -> Result<AuxInst, KernelErr> {
    let c_us: Vec<Rc<Level>> = aux
        .container_us
        .iter()
        .map(|l| Level::subst_params(l, ind_levels))
        .collect();
    let mut c_params = Vec::with_capacity(aux.closed_params.len());
    for cp in &aux.closed_params {
        let mut cur = subst_level_params(cp, ind_levels);
        for p in params {
            let ExprNode::Lam(_, body) = cur.as_ref() else {
                return Err(reject(line_no, "malformed closed auxiliary parameter"));
            };
            cur = instantiate(body, p);
        }
        c_params.push(cur);
    }
    let head = Rc::new(ExprNode::Const(aux.container_id, c_us.clone()));
    let family_at_params = mk_app_spine(head, &c_params);
    Ok(AuxInst {
        container_id: aux.container_id,
        c_us,
        c_params,
        num_indices: aux.num_indices,
        family_at_params,
    })
}

fn record_nested_in_expr(
    chk: &mut Checker,
    ind_ids: &[usize],
    param_tel: &Telescope,
    e: &Expr,
    aux_types: &mut Vec<AuxNestedType>,
    line_no: usize,
) -> Result<(), KernelErr> {
    if !contains_any_const(e, ind_ids) {
        return Ok(());
    }
    let mut cur = chk.whnf(e)?;
    let mut pushed = 0usize;
    while let ExprNode::Pi(dom, body) = cur.as_ref() {
        let fid = chk.push_local(dom.clone(), None);
        pushed += 1;
        cur = chk.whnf(&instantiate(body, &Rc::new(ExprNode::FVar(fid))))?;
    }
    let mut args = Vec::new();
    let head = collect_app_spine(&cur, &mut args);
    if let ExprNode::Const(c_id, c_us) = head.as_ref() {
        if !ind_ids.contains(c_id) {
            if let DeclKind::Inductive(info) = &chk.env.decls[*c_id].kind {
                let c_np = info.num_params;
                let c_ni = info.num_indices;
                if args.len() == c_np + c_ni
                    && args[..c_np].iter().any(|a| contains_any_const(a, ind_ids))
                {
                    let mut closed_params = Vec::with_capacity(c_np);
                    for a in &args[..c_np] {
                        let closed = close_schema(param_tel, (*a).clone(), true);
                        if has_fvars(&closed) {
                            for _ in 0..pushed {
                                chk.pop_local();
                            }
                            return Err(decline(
                                line_no,
                                InconclusiveReason::Unsupported,
                                "nested inductive parameter depends on local binder",
                            ));
                        }
                        closed_params.push(closed);
                    }
                    let already = aux_types.iter().any(|existing| {
                        existing.container_id == *c_id
                            && existing.container_us.len() == c_us.len()
                            && existing.closed_params.len() == closed_params.len()
                            && existing
                                .container_us
                                .iter()
                                .zip(c_us.iter())
                                .all(|(u1, u2)| {
                                    level_eq(u1, u2, &mut chk.level_fuel, line_no).unwrap_or(false)
                                })
                            && existing
                                .closed_params
                                .iter()
                                .zip(closed_params.iter())
                                .all(|(p1, p2)| p1 == p2 || chk.def_eq(p1, p2).unwrap_or(false))
                    });
                    if !already {
                        aux_types.push(AuxNestedType {
                            container_id: *c_id,
                            container_us: c_us.clone(),
                            closed_params,
                            num_indices: c_ni,
                        });
                    }
                }
            }
        }
    }
    for _ in 0..pushed {
        chk.pop_local();
    }
    Ok(())
}

fn collect_aux_nested_types(
    env: &KernelEnv,
    ind_ids: &[usize],
    ctor_ids_by_type: &[Vec<usize>],
    num_params: usize,
    nparams: usize,
    line_no: usize,
) -> Result<Vec<AuxNestedType>, KernelErr> {
    let mut aux_types: Vec<AuxNestedType> = Vec::new();
    for ctors in ctor_ids_by_type {
        for &cid in ctors {
            let (ctor_ty, nfields) = {
                let cd = &env.decls[cid];
                let DeclKind::Ctor(ci) = &cd.kind else {
                    unreachable!()
                };
                (cd.ty.clone(), ci.num_fields)
            };
            let mut chk = Checker::new(env, line_no);
            let mut cur = ctor_ty;
            let mut param_tel: Telescope = Vec::new();
            for _ in 0..num_params {
                let w = chk.whnf(&cur)?;
                let ExprNode::Pi(dom, body) = w.as_ref() else {
                    return Err(reject(line_no, "missing constructor parameter"));
                };
                let fid = chk.push_local(dom.clone(), None);
                param_tel.push((fid, dom.clone()));
                cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
            }
            for _ in 0..nfields {
                let w = chk.whnf(&cur)?;
                let ExprNode::Pi(dom, body) = w.as_ref() else {
                    return Err(reject(line_no, "missing constructor field"));
                };
                record_nested_in_expr(&mut chk, ind_ids, &param_tel, dom, &mut aux_types, line_no)?;
                let fid = chk.push_local(dom.clone(), None);
                cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
            }
        }
    }
    let ind_levels: Vec<Rc<Level>> = (0..nparams).map(Level::param).collect();
    let mut idx = 0usize;
    while idx < aux_types.len() {
        if aux_types.len() > 256 {
            return Err(decline(
                line_no,
                InconclusiveReason::StepBudgetExceeded,
                "too many auxiliary nested inductive types",
            ));
        }
        let aux = aux_types[idx].clone();
        let mut chk = Checker::new(env, line_no);
        let mut family_0 = env.decls[ind_ids[0]].ty.clone();
        let mut param_tel: Telescope = Vec::new();
        let mut params: Vec<Expr> = Vec::new();
        for _ in 0..num_params {
            let w = chk.whnf(&family_0)?;
            let ExprNode::Pi(dom, body) = w.as_ref() else {
                return Err(reject(line_no, "missing inductive parameter"));
            };
            let fid = chk.push_local(dom.clone(), None);
            let fv = Rc::new(ExprNode::FVar(fid));
            param_tel.push((fid, dom.clone()));
            params.push(fv.clone());
            family_0 = instantiate(body, &fv);
        }
        let inst = instantiate_aux(&aux, &ind_levels, &params, line_no)?;
        let ctors = match &env.decls[inst.container_id].kind {
            DeclKind::Inductive(info) => info.ctors.clone(),
            _ => unreachable!(),
        };
        for cid in ctors {
            let (ctor_ty, nfields) = {
                let cd = &env.decls[cid];
                let DeclKind::Ctor(ci) = &cd.kind else {
                    unreachable!()
                };
                (cd.ty.clone(), ci.num_fields)
            };
            let mut cur = subst_level_params(&ctor_ty, &inst.c_us);
            for p_val in &inst.c_params {
                let w = chk.whnf(&cur)?;
                let ExprNode::Pi(_, body) = w.as_ref() else {
                    return Err(reject(line_no, "nested container constructor missing param"));
                };
                cur = instantiate(body, p_val);
            }
            let mut pushed = 0usize;
            for _ in 0..nfields {
                let w = chk.whnf(&cur)?;
                let ExprNode::Pi(dom, body) = w.as_ref() else {
                    for _ in 0..pushed {
                        chk.pop_local();
                    }
                    return Err(reject(line_no, "nested container constructor missing field"));
                };
                record_nested_in_expr(&mut chk, ind_ids, &param_tel, dom, &mut aux_types, line_no)?;
                let fid = chk.push_local(dom.clone(), None);
                pushed += 1;
                cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
            }
            for _ in 0..pushed {
                chk.pop_local();
            }
        }
        idx += 1;
    }
    Ok(aux_types)
}

#[allow(clippy::too_many_arguments)]
fn infer_rec_target(
    env: &KernelEnv,
    ty: &Expr,
    ind_ids: &[usize],
    aux_types: &[AuxNestedType],
    num_params: usize,
    rec_nparams: usize,
    ind_nparams: usize,
    line_no: usize,
) -> Result<usize, KernelErr> {
    if ind_ids.len() == 1 && aux_types.is_empty() {
        return Ok(0);
    }
    let mut chk = Checker::new(env, line_no);
    let mut cur = ty.clone();
    let mut params = Vec::with_capacity(num_params);
    let mut last_dom: Option<Expr> = None;
    let mut binder_idx = 0usize;
    loop {
        let w = chk.whnf(&cur)?;
        match w.as_ref() {
            ExprNode::Pi(dom, body) => {
                last_dom = Some(dom.clone());
                let fid = chk.push_local(dom.clone(), None);
                let fv = Rc::new(ExprNode::FVar(fid));
                if binder_idx < num_params {
                    params.push(fv.clone());
                }
                binder_idx += 1;
                cur = instantiate(body, &fv);
            }
            _ => break,
        }
    }
    let major_dom = last_dom.ok_or_else(|| reject(line_no, "recursor type has no binders"))?;
    let wdom = chk.whnf(&major_dom)?;
    let mut args = Vec::new();
    let head = collect_app_spine(&wdom, &mut args);
    if let ExprNode::Const(d, _) = head.as_ref() {
        if let Some(pos) = ind_ids.iter().position(|&id| id == *d) {
            return Ok(pos);
        }
        let extra = rec_nparams.saturating_sub(ind_nparams);
        let ind_levels: Vec<Rc<Level>> = (extra..rec_nparams).map(Level::param).collect();
        for (a_idx, aux) in aux_types.iter().enumerate() {
            if *d == aux.container_id {
                let inst = instantiate_aux(aux, &ind_levels, &params, line_no)?;
                if args.len() == inst.c_params.len() + inst.num_indices {
                    let mut match_ok = true;
                    for (a, b) in args[..inst.c_params.len()].iter().zip(inst.c_params.iter()) {
                        if !chk.def_eq(a, b)? {
                            match_ok = false;
                            break;
                        }
                    }
                    if match_ok {
                        return Ok(ind_ids.len() + a_idx);
                    }
                }
            }
        }
    }
    Err(reject(
        line_no,
        "recursor major premise does not match any inductive in mutual group",
    ))
}

pub fn verify_inductive_group(
    env: &mut KernelEnv,
    group: PendingMutualInductive,
    line_no: usize,
) -> Result<VerifiedInductiveGroup, KernelErr> {
    let PendingMutualInductive { types, recs } = group;
    if types.is_empty() {
        return Err(reject(line_no, "inductive group has no types"));
    }
    let m = types.len();
    let nparams = types[0].nparams;
    let num_params = types[0].num_params;

    for t in &types {
        if has_loose_bvars(&t.ty, 0) {
            return Err(reject(line_no, "inductive type has loose bound variables"));
        }
        if t.nparams != nparams || t.num_params != num_params {
            return Err(reject(
                line_no,
                "mutual inductive types disagree on levelParams or numParams",
            ));
        }
    }

    // 1. Type-check every inductive type in the group, verify shared parameter
    //    binders are definitionally equal, and verify all result sorts agree.
    let mut ind_levels: Vec<Rc<Level>> = Vec::with_capacity(m);
    for (j, t) in types.iter().enumerate() {
        let mut chk = Checker::new(env, line_no);
        let ty_ty = chk.infer_type(&t.ty)?;
        let _ = chk.ensure_sort(&ty_ty)?;
        let mut cur = t.ty.clone();
        let mut base = types[0].ty.clone();
        for _ in 0..num_params {
            let w = chk.whnf(&cur)?;
            match w.as_ref() {
                ExprNode::Pi(dom, body) => {
                    if j > 0 {
                        let wb = chk.whnf(&base)?;
                        let ExprNode::Pi(bdom, bbody) = wb.as_ref() else {
                            return Err(reject(
                                line_no,
                                "mutual inductive base type missing parameter",
                            ));
                        };
                        if !chk.def_eq(dom, bdom)? {
                            return Err(reject(
                                line_no,
                                "mutual inductive types disagree on parameter types",
                            ));
                        }
                        let fid = chk.push_local(dom.clone(), None);
                        let fv = Rc::new(ExprNode::FVar(fid));
                        base = instantiate(bbody, &fv);
                        cur = instantiate(body, &fv);
                    } else {
                        let fid = chk.push_local(dom.clone(), None);
                        cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
                    }
                }
                _ => {
                    return Err(reject(
                        line_no,
                        "inductive type has fewer binders than numParams",
                    ))
                }
            }
        }
        for _ in 0..t.num_indices {
            let w = chk.whnf(&cur)?;
            match w.as_ref() {
                ExprNode::Pi(dom, body) => {
                    let fid = chk.push_local(dom.clone(), None);
                    cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
                }
                _ => {
                    return Err(reject(
                        line_no,
                        "inductive type has fewer binders than numParams + numIndices",
                    ))
                }
            }
        }
        let w = chk.whnf(&cur)?;
        let lv = match w.as_ref() {
            ExprNode::Sort(l) => l.clone(),
            _ => return Err(reject(line_no, "inductive type does not end in a Sort")),
        };
        if j > 0 {
            let mut fuel = INIT_LEVEL_FUEL;
            if !level_eq(&lv, &ind_levels[0], &mut fuel, line_no)? {
                return Err(reject(
                    line_no,
                    "mutual inductive types live in different universe levels",
                ));
            }
        }
        ind_levels.push(lv);
    }

    let ind_level = ind_levels[0].clone();
    let is_prop = ind_level.is_zero();

    if !is_prop && (m > 1 || types[0].ctors.len() > 1) {
        let mut fuel = INIT_LEVEL_FUEL;
        if !level_leq(&Level::succ(Level::zero()), &ind_level, &mut fuel, line_no)? {
            return Err(decline(
                line_no,
                InconclusiveReason::Unsupported,
                "multi-constructor or mutual universe-polymorphic family can specialize to Prop",
            ));
        }
    }

    if is_prop && m > 1 && types.iter().any(|t| t.allows_large_elim) {
        return Err(reject(
            line_no,
            "mutual Prop inductive cannot claim allowsLargeElim",
        ));
    }

    // Register all m inductives provisionally so constructors across the mutual
    // group can reference any type in `ind_ids`.
    let mut ind_ids: Vec<usize> = Vec::with_capacity(m);
    let mut group_nis: Vec<usize> = Vec::with_capacity(m);
    for t in &types {
        group_nis.push(t.num_indices);
        let id = env.add_decl(Decl {
            name: t.name.clone(),
            nparams,
            ty: t.ty.clone(),
            kind: DeclKind::Inductive(IndInfo {
                is_structure: false,
                num_params,
                num_indices: t.num_indices,
                is_prop,
                ctors: Vec::new(),
            }),
        });
        ind_ids.push(id);
    }

    // 2. Check each constructor of each inductive type in the mutual group.
    let mut flat_ctor_ids: Vec<usize> = Vec::new();
    let mut ctor_ids_by_type: Vec<Vec<usize>> = Vec::with_capacity(m);
    let mut is_structure_0 = m == 1 && types[0].num_indices == 0 && types[0].ctors.len() == 1;
    let mut single_ctor_all_fields_prop_or_index = true;

    let type_names: Vec<String> = types.iter().map(|t| t.name.clone()).collect();
    let type_tys: Vec<Expr> = types.iter().map(|t| t.ty.clone()).collect();
    let type_allows_large: Vec<bool> = types.iter().map(|t| t.allows_large_elim).collect();

    for (j, t) in types.into_iter().enumerate() {
        let ind_id = ind_ids[j];
        let num_indices = t.num_indices;
        let mut ctor_ids = Vec::with_capacity(t.ctors.len());

        for c in t.ctors.into_iter() {
            if has_loose_bvars(&c.ty, 0) {
                return Err(reject(
                    line_no,
                    "constructor type has loose bound variables",
                ));
            }
            let mut chk = Checker::new(env, line_no);
            let cty_ty = chk.infer_type(&c.ty)?;
            let _ = chk.ensure_sort(&cty_ty)?;

            let mut cur = c.ty.clone();
            let mut family = t.ty.clone();
            let mut param_fvars = Vec::new();
            for _ in 0..num_params {
                let w = chk.whnf(&cur)?;
                match w.as_ref() {
                    ExprNode::Pi(dom, body) => {
                        let expected = chk.whnf(&family)?;
                        let ExprNode::Pi(expected_dom, expected_body) = expected.as_ref() else {
                            return Err(reject(line_no, "missing inductive parameter"));
                        };
                        if contains_any_const(dom, &ind_ids) || !chk.def_eq(dom, expected_dom)? {
                            return Err(reject(
                                line_no,
                                "constructor parameter differs from inductive parameter",
                            ));
                        }
                        let fid = chk.push_local(dom.clone(), None);
                        let fv = Rc::new(ExprNode::FVar(fid));
                        family = instantiate(expected_body, &fv);
                        param_fvars.push(fv.clone());
                        cur = instantiate(body, &fv);
                    }
                    _ => {
                        return Err(reject(
                            line_no,
                            format!("constructor '{}' has fewer binders than numParams", c.name),
                        ))
                    }
                }
            }

            let mut field_fids = Vec::new();
            let mut field_is_prop = Vec::new();
            for _ in 0..c.num_fields {
                let w = chk.whnf(&cur)?;
                match w.as_ref() {
                    ExprNode::Pi(dom, body) => {
                        if m == 1 {
                            is_structure_0 &= !contains_any_const(dom, &ind_ids);
                        }
                        // Check mutual & nested strict positivity + universe containment in dom
                        let mut visited_containers = Vec::new();
                        check_strict_positivity_group(
                            &mut chk,
                            &ind_ids,
                            &ind_level,
                            is_prop,
                            dom,
                            &mut visited_containers,
                            line_no,
                        )?;

                        // Check field universe fits in ind_level (unless inductive is in Prop)
                        let f_sort_expr = chk.infer_type(dom)?;
                        let f_level = chk.ensure_sort(&f_sort_expr)?;
                        field_is_prop.push(f_level.is_zero());
                        if !is_prop
                            && !level_leq(&f_level, &ind_level, &mut chk.level_fuel, line_no)?
                        {
                            return Err(reject(
                                line_no,
                                format!(
                                    "constructor '{}' field universe is larger than inductive universe",
                                    c.name
                                ),
                            ));
                        }

                        let fid = chk.push_local(dom.clone(), None);
                        field_fids.push(fid);
                        cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
                    }
                    _ => {
                        return Err(reject(
                            line_no,
                            format!("constructor '{}' has fewer binders than numFields", c.name),
                        ))
                    }
                }
            }

            // Return type must be `Ind_j params indices`
            let wret = chk.whnf(&cur)?;
            let mut ret_args = Vec::new();
            let ret_head = collect_app_spine(&wret, &mut ret_args);
            match ret_head.as_ref() {
                ExprNode::Const(d, us) if *d == ind_id => {
                    if us.len() != nparams {
                        return Err(reject(line_no, "constructor return type wrong level arity"));
                    }
                    for (i, u) in us.iter().enumerate() {
                        if !level_eq(u, &Level::param(i), &mut chk.level_fuel, line_no)? {
                            return Err(reject(
                                line_no,
                                "constructor return type universe params mismatch",
                            ));
                        }
                    }
                }
                _ => {
                    return Err(reject(
                        line_no,
                        format!(
                            "constructor '{}' does not return inductive '{}'",
                            c.name, t.name
                        ),
                    ))
                }
            }
            if ret_args.len() != num_params + num_indices {
                return Err(reject(
                    line_no,
                    format!("constructor '{}' return type wrong argument count", c.name),
                ));
            }
            for (p, pf) in param_fvars.iter().enumerate() {
                if !chk.def_eq(ret_args[p], pf)? {
                    return Err(reject(
                        line_no,
                        format!("constructor '{}' return type param mismatch", c.name),
                    ));
                }
            }
            for idx_arg in &ret_args[num_params..] {
                if contains_any_const(idx_arg, &ind_ids) {
                    return Err(reject(
                        line_no,
                        format!(
                            "constructor '{}' return index mentions inductive group",
                            c.name
                        ),
                    ));
                }
            }

            // For 1-ctor single Prop large elimination: every non-Prop field must appear in an index
            if m == 1 {
                for (idx_f, &fid) in field_fids.iter().enumerate() {
                    if !field_is_prop[idx_f] {
                        let in_index = ret_args[num_params..]
                            .iter()
                            .any(|index| matches!(index.as_ref(), ExprNode::FVar(i) if *i == fid));
                        if !in_index {
                            single_ctor_all_fields_prop_or_index = false;
                        }
                    }
                }
            }

            let cid = env.add_decl(Decl {
                name: c.name,
                nparams,
                ty: c.ty,
                kind: DeclKind::Ctor(CtorInfo {
                    ind_id,
                    num_params,
                    num_fields: c.num_fields,
                }),
            });
            ctor_ids.push(cid);
            flat_ctor_ids.push(cid);
        }

        ctor_ids_by_type.push(ctor_ids);
    }

    // 3. Large elimination check for single Prop inductives
    if m == 1 && is_prop && type_allows_large[0] {
        let valid_large = match ctor_ids_by_type[0].len() {
            0 => true,
            1 => single_ctor_all_fields_prop_or_index,
            _ => false,
        };
        if !valid_large {
            return Err(reject(
                line_no,
                format!(
                    "Prop inductive '{}' invalidly claims allowsLargeElim",
                    type_names[0]
                ),
            ));
        }
    }

    for j in 0..m {
        if let DeclKind::Inductive(ref mut info) = env.decls[ind_ids[j]].kind {
            info.ctors = ctor_ids_by_type[j].clone();
            info.is_structure = m == 1 && is_structure_0;
        }
    }

    if m == 1 && type_names[0] == "Nat" {
        let ind_id = ind_ids[0];
        let ctor_ids = &ctor_ids_by_type[0];
        let nat = Rc::new(ExprNode::Const(ind_id, Vec::new()));
        let successor = Rc::new(ExprNode::Pi(nat.clone(), nat.clone()));
        let valid = nparams == 0
            && num_params == 0
            && group_nis[0] == 0
            && type_tys[0] == Rc::new(ExprNode::Sort(Level::succ(Level::zero())))
            && ctor_ids.len() == 2
            && env.decls[ctor_ids[0]].name == "Nat.zero"
            && env.decls[ctor_ids[0]].ty == nat
            && env.decls[ctor_ids[1]].name == "Nat.succ"
            && env.decls[ctor_ids[1]].ty == successor;
        if !valid {
            return Err(reject(line_no, "invalid primitive Nat declaration"));
        }
        env.nat_id = Some(ind_id);
        env.nat_zero_id = Some(ctor_ids[0]);
        env.nat_succ_id = Some(ctor_ids[1]);
    }

    // 4. Collect auxiliary nested inductive types (if any), then register and check recursors
    let aux_types = collect_aux_nested_types(
        env,
        &ind_ids,
        &ctor_ids_by_type,
        num_params,
        nparams,
        line_no,
    )?;
    let total_types = m + aux_types.len();

    let base_rec_kid = env.decls.len();
    let mut rec_targets: Vec<usize> = Vec::with_capacity(recs.len());
    let mut rec_kids_by_type: Vec<Option<(usize, usize)>> = vec![None; total_types];
    for (r_idx, r) in recs.iter().enumerate() {
        let target = infer_rec_target(
            env,
            &r.ty,
            &ind_ids,
            &aux_types,
            num_params,
            r.nparams,
            nparams,
            line_no,
        )?;
        let target_ni = if target < m {
            group_nis[target]
        } else {
            aux_types[target - m].num_indices
        };
        if let Some(ni) = r.num_indices {
            if ni != target_ni {
                return Err(reject(
                    line_no,
                    "recursor numIndices disagrees with target inductive",
                ));
            }
        }
        if total_types > 1 {
            if rec_kids_by_type[target].is_some() {
                return Err(reject(
                    line_no,
                    "duplicate recursor for mutual or nested inductive type",
                ));
            }
            rec_kids_by_type[target] = Some((base_rec_kid + r_idx, r.nparams));
        }
        rec_targets.push(target);
    }

    let mut rec_ids = Vec::with_capacity(recs.len());
    for (r, target) in recs.into_iter().zip(rec_targets) {
        let large_elim = if m == 1 && aux_types.is_empty() {
            !is_prop
                || ctor_ids_by_type[0].is_empty()
                || (ctor_ids_by_type[0].len() == 1 && single_ctor_all_fields_prop_or_index)
        } else {
            !is_prop
        };
        let call_map: Vec<Option<(usize, usize)>> = if total_types == 1 {
            vec![Some((env.decls.len(), r.nparams))]
        } else {
            rec_kids_by_type.clone()
        };
        let rules = derive_recursor_group(
            env,
            &ind_ids,
            &group_nis,
            &aux_types,
            target,
            large_elim,
            &r,
            &call_map,
            line_no,
        )?;
        let (target_ind_id, target_ni) = if target < m {
            (ind_ids[target], group_nis[target])
        } else {
            (
                aux_types[target - m].container_id,
                aux_types[target - m].num_indices,
            )
        };
        let rid = env.add_decl(Decl {
            name: r.name,
            nparams: r.nparams,
            ty: r.ty,
            kind: DeclKind::Rec(RecInfo {
                ind_id: target_ind_id,
                num_params,
                num_indices: target_ni,
                num_motives: r.num_motives,
                num_minors: r.num_minors,
                is_k: r.is_k,
                rules,
            }),
        });
        rec_ids.push(rid);
    }

    Ok(VerifiedInductiveGroup {
        ind_ids,
        ctor_ids: flat_ctor_ids,
        rec_ids,
    })
}

// Build eliminators from constructor telescopes. Only the resulting closed
// syntax can be installed. In particular a rule whose RHS mentions a
// recursor must have exactly the recursive call on the corresponding subterm.
type Telescope = Vec<(u32, Expr)>;

struct Schema {
    next: u32,
    line: usize,
}

impl Schema {
    fn bind(&mut self, tel: &mut Telescope, dom: Expr) -> Expr {
        let id = self.next;
        self.next += 1;
        tel.push((id, dom));
        Rc::new(ExprNode::FVar(id))
    }

    fn open(&mut self, ty: &mut Expr, tel: &mut Telescope) -> Result<Expr, KernelErr> {
        let ExprNode::Pi(dom, body) = ty.as_ref() else {
            return Err(decline(
                self.line,
                InconclusiveReason::Unsupported,
                "recursor schema requires an explicit Pi telescope",
            ));
        };
        let var = self.bind(tel, dom.clone());
        *ty = instantiate(body, &var);
        Ok(var)
    }
}

fn close_schema(tel: &Telescope, mut body: Expr, lambda: bool) -> Expr {
    for (id, dom) in tel.iter().rev() {
        let scoped = abstract_fvar(&body, *id);
        body = Rc::new(if lambda {
            ExprNode::Lam(dom.clone(), scoped)
        } else {
            ExprNode::Pi(dom.clone(), scoped)
        });
    }
    body
}

#[allow(clippy::too_many_arguments)]
fn derive_recursor_group(
    env: &KernelEnv,
    ind_ids: &[usize],
    group_nis: &[usize],
    aux_types: &[AuxNestedType],
    target: usize,
    large: bool,
    rec: &PendingRec,
    rec_kids_by_type: &[Option<(usize, usize)>],
    line: usize,
) -> Result<Vec<RecRule>, KernelErr> {
    let m = ind_ids.len();
    let total_types = m + aux_types.len();
    let base_decl = &env.decls[ind_ids[0]];
    let DeclKind::Inductive(base_info) = &base_decl.kind else {
        unreachable!()
    };

    if rec.num_motives != total_types {
        if rec.num_motives > total_types {
            return Err(decline(
                line,
                InconclusiveReason::Unsupported,
                "multiple recursor motives",
            ));
        }
        return Err(reject(
            line,
            "recursor has fewer motives than inductive types in group",
        ));
    }

    let mut all_ctors: Vec<(usize, usize)> = Vec::new();
    for (k, &iid) in ind_ids.iter().enumerate() {
        let DeclKind::Inductive(info) = &env.decls[iid].kind else {
            unreachable!()
        };
        for &cid in &info.ctors {
            all_ctors.push((k, cid));
        }
    }
    for (a_idx, aux) in aux_types.iter().enumerate() {
        let DeclKind::Inductive(info) = &env.decls[aux.container_id].kind else {
            unreachable!()
        };
        for &cid in &info.ctors {
            all_ctors.push((m + a_idx, cid));
        }
    }

    let target_ctors: &[usize] = if target < m {
        let DeclKind::Inductive(info) = &env.decls[ind_ids[target]].kind else {
            unreachable!()
        };
        &info.ctors
    } else {
        let DeclKind::Inductive(info) = &env.decls[aux_types[target - m].container_id].kind else {
            unreachable!()
        };
        &info.ctors
    };

    if rec.num_minors != all_ctors.len() || rec.rules.len() != target_ctors.len() {
        return Err(reject(
            line,
            "recursor case count differs from constructor count",
        ));
    }
    if rec.is_k
        && !(m == 1
            && aux_types.is_empty()
            && base_info.is_prop
            && base_info.ctors.len() == 1
            && matches!(&env.decls[base_info.ctors[0]].kind, DeclKind::Ctor(c) if c.num_fields == 0))
    {
        return Err(reject(
            line,
            "K reduction requires one fieldless constructor in a single Prop inductive",
        ));
    }
    let extra = rec.nparams.checked_sub(base_decl.nparams);
    let elim_level = match extra {
        Some(0) => Level::zero(),
        Some(1) if large => Level::param(0),
        _ => return Err(reject(line, "invalid recursor elimination universe")),
    };
    let levels: Vec<_> = (0..rec.nparams).map(Level::param).collect();
    let ind_levels = levels[rec.nparams - base_decl.nparams..].to_vec();
    let mut schema = Schema { next: 1, line };
    let mut prefix = Vec::new();

    // Open shared family parameters from type 0
    let mut base_family = subst_level_params(&base_decl.ty, &ind_levels);
    let mut params = Vec::new();
    for _ in 0..base_info.num_params {
        params.push(schema.open(&mut base_family, &mut prefix)?);
    }

    let aux_insts: Vec<AuxInst> = aux_types
        .iter()
        .map(|a| instantiate_aux(a, &ind_levels, &params, line))
        .collect::<Result<Vec<_>, _>>()?;

    // Build one motive per inductive type (primary + auxiliary nested) in the expanded group
    let ind_heads: Vec<Expr> = ind_ids
        .iter()
        .map(|&iid| Rc::new(ExprNode::Const(iid, ind_levels.clone())))
        .collect();
    let mut motives: Vec<Expr> = Vec::with_capacity(total_types);
    let mut target_indices_tel = Vec::new();
    let mut target_indices = Vec::new();
    let mut prefix_args = params.clone();

    let mut chk = Checker::new(env, line);
    for k in 0..total_types {
        let (mut family_k, ni_k, family_at_params) = if k < m {
            let mut fk = subst_level_params(&env.decls[ind_ids[k]].ty, &ind_levels);
            for param in &params {
                let ExprNode::Pi(_, body) = fk.as_ref() else {
                    return Err(decline(
                        line,
                        InconclusiveReason::Unsupported,
                        "recursor schema requires an explicit Pi telescope",
                    ));
                };
                fk = instantiate(body, param);
            }
            (fk, group_nis[k], mk_app_spine(ind_heads[k].clone(), &params))
        } else {
            let aux = &aux_insts[k - m];
            let mut fk = subst_level_params(&env.decls[aux.container_id].ty, &aux.c_us);
            for param in &aux.c_params {
                fk = chk.whnf(&fk)?;
                let ExprNode::Pi(_, body) = fk.as_ref() else {
                    return Err(decline(
                        line,
                        InconclusiveReason::Unsupported,
                        "recursor schema requires an explicit Pi telescope",
                    ));
                };
                fk = instantiate(body, param);
            }
            (fk, aux.num_indices, aux.family_at_params.clone())
        };
        let mut indices_tel_k = Vec::new();
        let mut indices_k = Vec::new();
        for _ in 0..ni_k {
            indices_k.push(schema.open(&mut family_k, &mut indices_tel_k)?);
        }
        let major_k = schema.bind(
            &mut indices_tel_k,
            mk_app_spine(family_at_params, &indices_k),
        );
        indices_k.push(major_k);
        let motive_ty_k =
            close_schema(&indices_tel_k, Rc::new(ExprNode::Sort(elim_level.clone())), false);
        let motive_k = schema.bind(&mut prefix, motive_ty_k);
        motives.push(motive_k.clone());
        prefix_args.push(motive_k);
        if k == target {
            target_indices_tel = indices_tel_k;
            target_indices = indices_k;
        }
    }

    let match_group_indices = |chk: &mut Checker, ty: &Expr| -> Result<(usize, Vec<Expr>), KernelErr> {
        let mut args = Vec::new();
        let head = collect_app_spine(ty, &mut args);
        if let Some(q) = ind_heads.iter().position(|h| h == head) {
            if args.len() != params.len() + group_nis[q]
                || !args
                    .iter()
                    .take(params.len())
                    .zip(&params)
                    .all(|(a, b)| *a == b)
            {
                return Err(decline(
                    line,
                    InconclusiveReason::Unsupported,
                    "recursor requires uniform family parameters",
                ));
            }
            return Ok((q, args.into_iter().skip(params.len()).cloned().collect()));
        }
        if let ExprNode::Const(c_id, c_us) = head.as_ref() {
            for (a_idx, aux) in aux_insts.iter().enumerate() {
                if *c_id == aux.container_id
                    && c_us.len() == aux.c_us.len()
                    && args.len() == aux.c_params.len() + aux.num_indices
                    && c_us
                        .iter()
                        .zip(aux.c_us.iter())
                        .all(|(u1, u2)| level_eq(u1, u2, &mut chk.level_fuel, line).unwrap_or(false))
                {
                    let mut params_match = true;
                    for (a, b) in args[..aux.c_params.len()].iter().zip(aux.c_params.iter()) {
                        if *a != b && !chk.def_eq(a, b)? {
                            params_match = false;
                            break;
                        }
                    }
                    if params_match {
                        return Ok((
                            m + a_idx,
                            args.into_iter().skip(aux.c_params.len()).cloned().collect(),
                        ));
                    }
                }
            }
        }
        Err(decline(
            line,
            InconclusiveReason::Unsupported,
            "recursor requires uniform family parameters",
        ))
    };

    type RecCall = (usize, Telescope, Vec<Expr>);
    let mut target_cases: Vec<(usize, Telescope, Expr, Vec<RecCall>)> = Vec::new();

    for &(k, cid) in &all_ctors {
        let ctor = &env.decls[cid];
        let DeclKind::Ctor(ci) = &ctor.kind else {
            unreachable!()
        };
        let mut ty = if k < m {
            let mut t = subst_level_params(&ctor.ty, &ind_levels);
            for (param, (_, expected)) in params.iter().zip(&prefix) {
                let ExprNode::Pi(dom, body) = t.as_ref() else {
                    return Err(reject(line, "missing constructor parameter"));
                };
                if dom != expected {
                    return Err(reject(
                        line,
                        "constructor parameter type differs from family",
                    ));
                }
                t = instantiate(body, param);
            }
            t
        } else {
            let aux = &aux_insts[k - m];
            let mut t = subst_level_params(&ctor.ty, &aux.c_us);
            for param in &aux.c_params {
                t = chk.whnf(&t)?;
                let ExprNode::Pi(_, body) = t.as_ref() else {
                    return Err(reject(line, "missing nested constructor parameter"));
                };
                t = instantiate(body, param);
            }
            t
        };
        let mut fields = Vec::new();
        let mut field_args = Vec::new();
        let mut ih_tel = Vec::new();
        let mut calls: Vec<RecCall> = Vec::new();
        for _ in 0..ci.num_fields {
            if !matches!(ty.as_ref(), ExprNode::Pi(..)) {
                ty = chk.whnf(&ty)?;
            }
            let field = schema.open(&mut ty, &mut fields)?;
            let mut result = fields.last().unwrap().1.clone();
            field_args.push(field.clone());
            if !contains_any_const(&result, ind_ids) {
                continue;
            }
            let mut inner = Vec::new();
            let mut local_args = Vec::new();
            loop {
                if !matches!(result.as_ref(), ExprNode::Pi(..)) {
                    let wr = chk.whnf(&result)?;
                    if !matches!(wr.as_ref(), ExprNode::Pi(..)) {
                        result = wr;
                        break;
                    }
                    result = wr;
                }
                local_args.push(schema.open(&mut result, &mut inner)?);
            }
            let (q, mut rec_args) = match_group_indices(&mut chk, &result)?;
            rec_args.push(mk_app_spine(field, &local_args));
            let ih = mk_app_spine(motives[q].clone(), &rec_args);
            schema.bind(&mut ih_tel, close_schema(&inner, ih, false));
            calls.push((q, inner, rec_args));
        }
        if k >= m {
            ty = chk.whnf(&ty)?;
        }
        let (ret_q, mut ret) = match_group_indices(&mut chk, &ty)?;
        if ret_q != k {
            return Err(reject(
                line,
                "constructor return type does not match its inductive type",
            ));
        }
        let ctor_at_params = if k < m {
            mk_app_spine(Rc::new(ExprNode::Const(cid, ind_levels.clone())), &params)
        } else {
            let aux = &aux_insts[k - m];
            mk_app_spine(
                Rc::new(ExprNode::Const(cid, aux.c_us.clone())),
                &aux.c_params,
            )
        };
        ret.push(mk_app_spine(ctor_at_params, &field_args));
        let case_ty = close_schema(&ih_tel, mk_app_spine(motives[k].clone(), &ret), false);
        let minor = schema.bind(&mut prefix, close_schema(&fields, case_ty, false));
        prefix_args.push(minor.clone());
        if k == target {
            target_cases.push((cid, fields, mk_app_spine(minor, &field_args), calls));
        }
    }

    let ret = close_schema(
        &target_indices_tel,
        mk_app_spine(motives[target].clone(), &target_indices),
        false,
    );
    let expected = close_schema(&prefix, ret, false);
    let supplied_sort = chk.infer_type(&rec.ty)?;
    chk.ensure_sort(&supplied_sort)?;
    if !chk.def_eq(&expected, &rec.ty)? {
        return Err(reject(
            line,
            "recursor type differs from the derived eliminator",
        ));
    }

    let mut rules = Vec::new();
    for (cid, fields, mut body, calls) in target_cases {
        for (q, inner, args) in calls {
            let Some((rec_kid_q, rec_nparams_q)) = rec_kids_by_type[q] else {
                return Err(reject(
                    line,
                    "mutual recursor missing target recursor for recursive field",
                ));
            };
            if rec_nparams_q != rec.nparams {
                return Err(reject(
                    line,
                    "mutual recursors disagree on universe parameter count",
                ));
            }
            let recurse_q = mk_app_spine(
                Rc::new(ExprNode::Const(rec_kid_q, levels.clone())),
                &prefix_args,
            );
            let call = close_schema(&inner, mk_app_spine(recurse_q, &args), true);
            body = Rc::new(ExprNode::App(body, call));
        }
        let rhs = close_schema(&prefix, close_schema(&fields, body, true), true);
        let supplied = rec
            .rules
            .iter()
            .find(|r| r.ctor_name == env.decls[cid].name)
            .ok_or_else(|| reject(line, "recursor rule missing for constructor"))?;
        if fields.len() != supplied.nfields || !rule_matches(&mut chk, &rhs, &supplied.rhs)? {
            return Err(reject(
                line,
                "recursor rule differs from the derived computation rule",
            ));
        }
        rules.push(RecRule {
            ctor_id: cid,
            nfields: fields.len(),
            rhs,
        });
    }
    Ok(rules)
}

// Binder domains may differ by conversion (e.g. an outParam abbreviation).
// Preserve the generated computation exactly, including every recursive call.
fn rule_matches(chk: &mut Checker, expected: &Expr, supplied: &Expr) -> Result<bool, KernelErr> {
    if expected == supplied {
        return Ok(true);
    }
    if let (ExprNode::Lam(d, b), ExprNode::Lam(other, body)) =
        (expected.as_ref(), supplied.as_ref())
    {
        let sort = chk.infer_type(other)?;
        chk.ensure_sort(&sort)?;
        if !chk.def_eq(d, other)? {
            return Ok(false);
        }
        let var = Rc::new(ExprNode::FVar(chk.push_local(d.clone(), None)));
        let result = rule_matches(chk, &instantiate(b, &var), &instantiate(body, &var));
        chk.pop_local();
        return result;
    }
    Ok(false)
}

type VisitedContainer = (usize, Vec<Rc<Level>>, Vec<Expr>);

#[allow(clippy::too_many_arguments)]
fn check_strict_positivity_group(
    chk: &mut Checker,
    group_ids: &[usize],
    ind_level: &Rc<Level>,
    is_prop: bool,
    e: &Expr,
    visited_containers: &mut Vec<VisitedContainer>,
    line_no: usize,
) -> Result<(), KernelErr> {
    if !contains_any_const(e, group_ids) {
        return Ok(());
    }
    let w = chk.whnf(e)?;
    match w.as_ref() {
        ExprNode::Pi(dom, body) => {
            if contains_any_const(dom, group_ids) {
                return Err(reject(
                    line_no,
                    "non-strictly-positive occurrence of inductive in constructor argument",
                ));
            }
            let fid = chk.push_local(dom.clone(), None);
            let res = check_strict_positivity_group(
                chk,
                group_ids,
                ind_level,
                is_prop,
                &instantiate(body, &Rc::new(ExprNode::FVar(fid))),
                visited_containers,
                line_no,
            );
            chk.pop_local();
            res
        }
        _ => {
            let mut args = Vec::new();
            let head = collect_app_spine(&w, &mut args);
            match head.as_ref() {
                ExprNode::Const(d, _) if group_ids.contains(d) => {
                    for a in args {
                        if contains_any_const(a, group_ids) {
                            return Err(reject(
                                line_no,
                                "inductive occurs in its own index argument",
                            ));
                        }
                    }
                    Ok(())
                }
                ExprNode::Const(c_id, c_us) => {
                    let (c_np, c_ni, c_ctors) = match &chk.env.decls[*c_id].kind {
                        DeclKind::Inductive(info) => {
                            (info.num_params, info.num_indices, info.ctors.clone())
                        }
                        _ => {
                            return Err(reject(
                                line_no,
                                "non-strictly-positive occurrence of inductive",
                            ));
                        }
                    };
                    if args.len() != c_np + c_ni {
                        return Err(reject(
                            line_no,
                            "nested inductive container has wrong arity",
                        ));
                    }
                    for idx_arg in &args[c_np..] {
                        if contains_any_const(idx_arg, group_ids) {
                            return Err(reject(
                                line_no,
                                "nested inductive occurs in container index argument",
                            ));
                        }
                    }
                    // Guard against phantom-parameter / Lean #14576 escapes (e.g. `Phantom (Bad -> False)`).
                    for p_arg in &args[..c_np] {
                        if contains_any_const(p_arg, group_ids) {
                            check_strict_positivity_group(
                                chk,
                                group_ids,
                                ind_level,
                                is_prop,
                                p_arg,
                                visited_containers,
                                line_no,
                            )?;
                        }
                    }
                    let c_params: Vec<Expr> = args[..c_np].iter().map(|&x| x.clone()).collect();
                    let mut already_visited = false;
                    for (vc_id, vc_us, vc_params) in visited_containers.iter() {
                        if *vc_id == *c_id
                            && vc_us.len() == c_us.len()
                            && vc_params.len() == c_params.len()
                        {
                            let us_eq = vc_us.iter().zip(c_us.iter()).all(|(a, b)| {
                                level_eq(a, b, &mut chk.level_fuel, line_no).unwrap_or(false)
                            });
                            if us_eq {
                                let mut params_eq = true;
                                for (a, b) in vc_params.iter().zip(c_params.iter()) {
                                    if !chk.def_eq(a, b)? {
                                        params_eq = false;
                                        break;
                                    }
                                }
                                if params_eq {
                                    already_visited = true;
                                    break;
                                }
                            }
                        }
                    }
                    if already_visited {
                        return Ok(());
                    }
                    visited_containers.push((*c_id, c_us.clone(), c_params.clone()));
                    if visited_containers.len() > 256 {
                        return Err(decline(
                            line_no,
                            InconclusiveReason::StepBudgetExceeded,
                            "nested inductive container nesting depth exceeded",
                        ));
                    }

                    for ctor_id in c_ctors {
                        let (ctor_ty_raw, ctor_nfields) = {
                            let cd = &chk.env.decls[ctor_id];
                            let DeclKind::Ctor(ci) = &cd.kind else {
                                unreachable!()
                            };
                            (cd.ty.clone(), ci.num_fields)
                        };
                        let mut cur = subst_level_params(&ctor_ty_raw, c_us);
                        for p_val in &c_params {
                            let wc = chk.whnf(&cur)?;
                            let ExprNode::Pi(_, body) = wc.as_ref() else {
                                return Err(reject(
                                    line_no,
                                    "nested container constructor missing param",
                                ));
                            };
                            cur = instantiate(body, p_val);
                        }
                        let mut pushed = 0usize;
                        for _ in 0..ctor_nfields {
                            let wc = chk.whnf(&cur)?;
                            let ExprNode::Pi(dom, body) = wc.as_ref() else {
                                for _ in 0..pushed {
                                    chk.pop_local();
                                }
                                return Err(reject(
                                    line_no,
                                    "nested container constructor missing field",
                                ));
                            };
                            check_strict_positivity_group(
                                chk,
                                group_ids,
                                ind_level,
                                is_prop,
                                dom,
                                visited_containers,
                                line_no,
                            )?;
                            let f_sort = chk.infer_type(dom)?;
                            let f_level = chk.ensure_sort(&f_sort)?;
                            if !is_prop
                                && !level_leq(&f_level, ind_level, &mut chk.level_fuel, line_no)?
                            {
                                for _ in 0..pushed {
                                    chk.pop_local();
                                }
                                return Err(reject(
                                    line_no,
                                    "nested inductive container field universe is larger than inductive universe",
                                ));
                            }
                            let fid = chk.push_local(dom.clone(), None);
                            pushed += 1;
                            cur = instantiate(body, &Rc::new(ExprNode::FVar(fid)));
                        }
                        for _ in 0..pushed {
                            chk.pop_local();
                        }
                    }
                    Ok(())
                }
                _ => Err(reject(
                    line_no,
                    "non-strictly-positive occurrence of inductive",
                )),
            }
        }
    }
}

pub fn verify_quot(
    env: &mut KernelEnv,
    name: String,
    nparams: usize,
    ty: Expr,
    kind: QuotKind,
    line_no: usize,
) -> Result<usize, KernelErr> {
    if has_loose_bvars(&ty, 0) {
        return Err(reject(line_no, "quot type has loose bound variables"));
    }
    let expected_nparams = match kind {
        QuotKind::Type | QuotKind::Ctor | QuotKind::Ind => 1,
        QuotKind::Lift => 2,
    };
    if nparams != expected_nparams {
        return Err(reject(
            line_no,
            format!(
                "quot '{}' has {} level params, expected {}",
                name, nparams, expected_nparams
            ),
        ));
    }
    let mut chk = Checker::new(env, line_no);
    let qty_ty = chk.infer_type(&ty)?;
    let _ = chk.ensure_sort(&qty_ty)?;

    let u = Level::param(0);
    let v = Level::param(1);
    let q = |a, r| -> Result<Expr, KernelErr> {
        Ok(mk_app_spine(
            quotient(env, QuotKind::Type, line_no)?,
            &[bv(a), bv(r)],
        ))
    };
    let (expected_name, tail) = match kind {
        QuotKind::Type => ("Quot", sort(u.clone())),
        QuotKind::Ctor => ("Quot.mk", pi(bv(1), q(2, 1)?)),
        QuotKind::Lift => {
            let equal_images = mk_app_spine(
                equality(env, v.clone(), line_no)?,
                &[
                    bv(4),
                    mk_app_spine(bv(3), &[bv(2)]),
                    mk_app_spine(bv(3), &[bv(1)]),
                ],
            );
            let respects = pi(
                bv(3),
                pi(
                    bv(4),
                    pi(mk_app_spine(bv(4), &[bv(1), bv(0)]), equal_images),
                ),
            );
            (
                "Quot.lift",
                pi(
                    sort(v),
                    pi(pi(bv(2), bv(1)), pi(respects, pi(q(4, 3)?, bv(3)))),
                ),
            )
        }
        QuotKind::Ind => {
            let mk = mk_app_spine(
                quotient(env, QuotKind::Ctor, line_no)?,
                &[bv(3), bv(2), bv(0)],
            );
            let minor = pi(bv(2), mk_app_spine(bv(1), &[mk]));
            (
                "Quot.ind",
                pi(
                    pi(q(1, 0)?, prop()),
                    pi(minor, pi(q(3, 2)?, mk_app_spine(bv(2), &[bv(0)]))),
                ),
            )
        }
    };
    if name != expected_name || ty != pi(sort(u), pi(pi(bv(0), pi(bv(1), prop())), tail)) {
        return Err(reject(
            line_no,
            "incorrect quotient primitive name or signature",
        ));
    }

    Ok(env.add_decl(Decl {
        name,
        nparams,
        ty,
        kind: DeclKind::Quot(kind),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn caches_respect_local_scope_and_reduction_mode() {
        let mut env = KernelEnv::new();
        let alias = env.add_decl(Decl {
            name: "Alias".into(),
            nparams: 0,
            ty: sort(Level::succ(Level::zero())),
            kind: DeclKind::Def {
                value: prop(),
                height: 1,
                is_opaque: false,
            },
        });
        let alias = constant(alias, &[]);
        let mut chk = Checker::new(&env, 0);
        assert_eq!(chk.whnf(&alias).unwrap(), prop());
        assert_eq!(chk.whnf_core(&alias).unwrap(), alias);

        let id = chk.push_local(sort(Level::succ(Level::zero())), Some(prop()));
        let local = Rc::new(ExprNode::FVar(id));
        assert!(chk.infer_type(&local).is_ok());
        assert_eq!(chk.whnf(&local).unwrap(), prop());
        assert!(chk.def_eq(&local, &prop()).unwrap());
        chk.pop_local();
        chk.push_local(prop(), None);
        assert!(chk.infer_type(&local).is_err());
        assert_eq!(chk.whnf(&local).unwrap(), local);
    }

    #[test]
    fn exhausted_fuel_is_never_cached_as_equality() {
        let env = KernelEnv::new();
        let mut chk = Checker::new(&env, 0);
        let t = prop();
        let u = sort(Level::succ(Level::zero()));
        chk.def_eq_fuel = 0;
        assert!(matches!(chk.def_eq(&t, &u), Err(KernelErr::Decline(..))));
        assert!(chk.equal.is_empty());
        chk.def_eq_fuel = INIT_DEF_EQ_FUEL;
        assert!(!chk.def_eq(&t, &u).unwrap());
        chk.def_eq_fuel = 0;
        assert!(!chk.def_eq(&t, &u).unwrap());
    }

    #[test]
    fn adversarial_forged_proj_rejected() {
        // Adversarial regression tests for leanprover/lean4#14576 & #16730:
        // forged Expr.proj (wrong struct, out-of-bounds field, multi-ctor, indexed) MUST REJECT.
        let mut env = KernelEnv::new();
        let type0 = sort(Level::succ(Level::zero()));

        // Structure A : Type 0 with 1 ctor A.mk : Prop -> A
        let ind_a = env.add_decl(Decl {
            name: "StructA".into(),
            nparams: 0,
            ty: type0.clone(),
            kind: DeclKind::Inductive(IndInfo {
                num_params: 0,
                num_indices: 0,
                ctors: Vec::new(),
                is_prop: false,
                is_structure: true,
            }),
        });
        let ctor_a = env.add_decl(Decl {
            name: "StructA.mk".into(),
            nparams: 0,
            ty: pi(prop(), constant(ind_a, &[])),
            kind: DeclKind::Ctor(CtorInfo {
                ind_id: ind_a,
                num_params: 0,
                num_fields: 1,
            }),
        });
        if let DeclKind::Inductive(ref mut info) = env.decls[ind_a].kind {
            info.ctors.push(ctor_a);
        }

        // Structure B : Type 0 with 1 ctor B.mk : Type 0 -> B
        let ind_b = env.add_decl(Decl {
            name: "StructB".into(),
            nparams: 0,
            ty: type0.clone(),
            kind: DeclKind::Inductive(IndInfo {
                num_params: 0,
                num_indices: 0,
                ctors: Vec::new(),
                is_prop: false,
                is_structure: true,
            }),
        });
        let ctor_b = env.add_decl(Decl {
            name: "StructB.mk".into(),
            nparams: 0,
            ty: pi(type0.clone(), constant(ind_b, &[])),
            kind: DeclKind::Ctor(CtorInfo {
                ind_id: ind_b,
                num_params: 0,
                num_fields: 1,
            }),
        });
        if let DeclKind::Inductive(ref mut info) = env.decls[ind_b].kind {
            info.ctors.push(ctor_b);
        }

        // Indexed inductive IdxS : Prop -> Type 0 (num_indices = 1, MUST reject Proj)
        let ind_idx = env.add_decl(Decl {
            name: "IndexedS".into(),
            nparams: 0,
            ty: pi(prop(), type0.clone()),
            kind: DeclKind::Inductive(IndInfo {
                num_params: 0,
                num_indices: 1,
                ctors: vec![ctor_a],
                is_prop: false,
                is_structure: true,
            }),
        });

        // Multi-ctor inductive (is_structure = false, MUST reject Proj)
        let ind_multi = env.add_decl(Decl {
            name: "MultiCtor".into(),
            nparams: 0,
            ty: type0,
            kind: DeclKind::Inductive(IndInfo {
                num_params: 0,
                num_indices: 0,
                ctors: vec![ctor_a, ctor_b],
                is_prop: false,
                is_structure: false,
            }),
        });

        let mut chk = Checker::new(&env, 1);
        let a_val = Rc::new(ExprNode::FVar(chk.push_local(constant(ind_a, &[]), None)));

        // 1. Valid projection on StructA.0 succeeds
        let ok_proj = Rc::new(ExprNode::Proj(ind_a, 0, a_val.clone()));
        assert!(chk.infer_type(&ok_proj).is_ok());

        // 2. Forged wrong-structure projection (StructB.0 applied to StructA value) -> REJECT
        let wrong_struct = Rc::new(ExprNode::Proj(ind_b, 0, a_val.clone()));
        assert!(matches!(chk.infer_type(&wrong_struct), Err(KernelErr::Reject(..))));

        // 3. Out-of-bounds field index (StructA.1 when num_fields = 1) -> REJECT
        let oob_proj = Rc::new(ExprNode::Proj(ind_a, 1, a_val.clone()));
        assert!(matches!(chk.infer_type(&oob_proj), Err(KernelErr::Reject(..))));

        // 4. Indexed inductive projection -> REJECT
        let idx_proj = Rc::new(ExprNode::Proj(ind_idx, 0, a_val.clone()));
        assert!(matches!(chk.infer_type(&idx_proj), Err(KernelErr::Reject(..))));

        // 5. Multi-constructor inductive projection -> REJECT
        let multi_proj = Rc::new(ExprNode::Proj(ind_multi, 0, a_val));
        assert!(matches!(chk.infer_type(&multi_proj), Err(KernelErr::Reject(..))));
    }
}
