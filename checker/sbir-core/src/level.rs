//! Sound and complete universe-level equivalence via exact IMax-parameter case splitting.
//!
//! For any two level expressions `L1`, `L2` over `Zero`, `Succ`, `Max`, `IMax`, `Param`:
//! 1. Collect all distinct `Param` IDs appearing anywhere inside the RHS of an `IMax`.
//! 2. For every boolean assignment (Zero vs Pos `p = p' + 1`) to those `IMax`-RHS parameters,
//!    every `IMax(a, b)` collapses deterministically to either `0` or `Max(a, b)`.
//! 3. Pure `Max`-expressions have a unique canonical normal form `(const_min, sorted [(p, offset)])`
//!    where `const_min = max(c, max_i offset_i)`. Two expressions are semantically equal on all
//!    assignments in N^k iff their canonical normal forms are identical on every branch.

use alloc::vec::Vec;
use sbir_format::{SbirView, LVL_IMAX, LVL_MAX, LVL_PARAM, LVL_SUCC, LVL_ZERO};

use crate::verdict::InconclusiveReason;

const MAX_IMAX_PARAMS: usize = 12;

#[derive(Clone, Debug, PartialEq, Eq)]
struct MaxForm {
    const_min: u32,
    /// Strictly sorted by `param_id`, unique `param_id`.
    params: Vec<(u32, u32)>,
}

impl MaxForm {
    fn zero() -> Self {
        Self {
            const_min: 0,
            params: Vec::new(),
        }
    }

    fn is_identically_zero(&self) -> bool {
        self.const_min == 0 && self.params.is_empty()
    }

    fn succ(mut self) -> Result<Self, InconclusiveReason> {
        self.const_min = self
            .const_min
            .checked_add(1)
            .ok_or(InconclusiveReason::LevelBudgetExceeded)?;
        for &mut (_, ref mut off) in &mut self.params {
            *off = off
                .checked_add(1)
                .ok_or(InconclusiveReason::LevelBudgetExceeded)?;
        }
        Ok(self)
    }

    fn max_with(mut self, other: Self) -> Self {
        self.const_min = self.const_min.max(other.const_min);
        for (p, off) in other.params {
            match self.params.binary_search_by_key(&p, |&(k, _)| k) {
                Ok(idx) => {
                    if off > self.params[idx].1 {
                        self.params[idx].1 = off;
                    }
                }
                Err(idx) => self.params.insert(idx, (p, off)),
            }
            if off > self.const_min {
                self.const_min = off;
            }
        }
        for &(_, off) in &self.params {
            if off > self.const_min {
                self.const_min = off;
            }
        }
        self
    }
}

fn collect_imax_rhs_params(
    view: &SbirView<'_>,
    lv_id: u32,
    in_rhs: bool,
    out: &mut Vec<u32>,
    budget: &mut u32,
) -> Result<(), InconclusiveReason> {
    if *budget == 0 {
        return Err(InconclusiveReason::LevelBudgetExceeded);
    }
    *budget -= 1;
    let Some(lv) = view.level(lv_id) else {
        return Err(InconclusiveReason::LevelBudgetExceeded);
    };
    match lv.tag {
        LVL_ZERO => Ok(()),
        LVL_PARAM => {
            if in_rhs {
                if let Err(pos) = out.binary_search(&lv.a) {
                    if out.len() >= MAX_IMAX_PARAMS {
                        return Err(InconclusiveReason::LevelBudgetExceeded);
                    }
                    out.insert(pos, lv.a);
                }
            }
            Ok(())
        }
        LVL_SUCC => collect_imax_rhs_params(view, lv.a, in_rhs, out, budget),
        LVL_MAX => {
            collect_imax_rhs_params(view, lv.a, in_rhs, out, budget)?;
            collect_imax_rhs_params(view, lv.b, in_rhs, out, budget)
        }
        LVL_IMAX => {
            collect_imax_rhs_params(view, lv.a, in_rhs, out, budget)?;
            collect_imax_rhs_params(view, lv.b, true, out, budget)
        }
        _ => Err(InconclusiveReason::LevelBudgetExceeded),
    }
}

fn eval_branch(
    view: &SbirView<'_>,
    lv_id: u32,
    imax_params: &[u32],
    pos_mask: u32,
    budget: &mut u32,
) -> Result<MaxForm, InconclusiveReason> {
    if *budget == 0 {
        return Err(InconclusiveReason::LevelBudgetExceeded);
    }
    *budget -= 1;
    let Some(lv) = view.level(lv_id) else {
        return Err(InconclusiveReason::LevelBudgetExceeded);
    };
    match lv.tag {
        LVL_ZERO => Ok(MaxForm::zero()),
        LVL_PARAM => {
            if let Ok(bit) = imax_params.binary_search(&lv.a) {
                if (pos_mask & (1u32 << bit)) == 0 {
                    // Assigned p = 0
                    Ok(MaxForm::zero())
                } else {
                    // Assigned p = p' + 1 (p' >= 0)
                    let params = alloc::vec![(lv.a, 1)];
                    Ok(MaxForm {
                        const_min: 1,
                        params,
                    })
                }
            } else {
                let params = alloc::vec![(lv.a, 0)];
                Ok(MaxForm {
                    const_min: 0,
                    params,
                })
            }
        }
        LVL_SUCC => eval_branch(view, lv.a, imax_params, pos_mask, budget)?.succ(),
        LVL_MAX => {
            let fa = eval_branch(view, lv.a, imax_params, pos_mask, budget)?;
            let fb = eval_branch(view, lv.b, imax_params, pos_mask, budget)?;
            Ok(fa.max_with(fb))
        }
        LVL_IMAX => {
            let fb = eval_branch(view, lv.b, imax_params, pos_mask, budget)?;
            if fb.is_identically_zero() {
                Ok(MaxForm::zero())
            } else {
                // Since every param in `b` was split into Zero or Pos (>= 1),
                // non-zero `fb` has `const_min >= 1`, so `b >= 1` identically on this branch.
                let fa = eval_branch(view, lv.a, imax_params, pos_mask, budget)?;
                Ok(fa.max_with(fb))
            }
        }
        _ => Err(InconclusiveReason::LevelBudgetExceeded),
    }
}

/// Exact universe-level equality: returns `Ok(true)` iff `L1 == L2` under all assignments.
pub fn level_eq(view: &SbirView<'_>, a: u32, b: u32) -> Result<bool, InconclusiveReason> {
    if a == b {
        return Ok(true);
    }
    let mut budget = view.header.level_budget;
    let mut imax_params = Vec::new();
    collect_imax_rhs_params(view, a, false, &mut imax_params, &mut budget)?;
    collect_imax_rhs_params(view, b, false, &mut imax_params, &mut budget)?;

    let branches = 1u32 << imax_params.len();
    for mask in 0..branches {
        let fa = eval_branch(view, a, &imax_params, mask, &mut budget)?;
        let fb = eval_branch(view, b, &imax_params, mask, &mut budget)?;
        if fa != fb {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Returns `Ok(true)` iff level `a` is semantically equal to `Zero` (`Prop`).
pub fn level_is_zero(view: &SbirView<'_>, a: u32) -> Result<bool, InconclusiveReason> {
    let mut budget = view.header.level_budget;
    let mut imax_params = Vec::new();
    collect_imax_rhs_params(view, a, false, &mut imax_params, &mut budget)?;
    let branches = 1u32 << imax_params.len();
    for mask in 0..branches {
        let fa = eval_branch(view, a, &imax_params, mask, &mut budget)?;
        if !fa.is_identically_zero() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Returns `Ok(true)` iff `w` is semantically equal to `IMax(u, v)`.
pub fn level_eq_imax(
    view: &SbirView<'_>,
    w: u32,
    u: u32,
    v: u32,
) -> Result<bool, InconclusiveReason> {
    let mut budget = view.header.level_budget;
    let mut imax_params = Vec::new();
    collect_imax_rhs_params(view, w, false, &mut imax_params, &mut budget)?;
    collect_imax_rhs_params(view, u, false, &mut imax_params, &mut budget)?;
    collect_imax_rhs_params(view, v, true, &mut imax_params, &mut budget)?;
    let branches = 1u32 << imax_params.len();
    for mask in 0..branches {
        let fw = eval_branch(view, w, &imax_params, mask, &mut budget)?;
        let fv = eval_branch(view, v, &imax_params, mask, &mut budget)?;
        let rhs = if fv.is_identically_zero() {
            MaxForm::zero()
        } else {
            let fu = eval_branch(view, u, &imax_params, mask, &mut budget)?;
            fu.max_with(fv)
        };
        if fw != rhs {
            return Ok(false);
        }
    }
    Ok(true)
}
