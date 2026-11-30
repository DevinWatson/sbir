//! Exact outwardly-rounded `DyadicBall` interval arithmetic (zero floating point).
//!
//! A `DyadicBall` `(m, e, err, err_e)` represents the exact closed real interval:
//!   `[ m * 2^e - err * 2^err_e,  m * 2^e + err * 2^err_e ]`
//! where `m : BigInt`, `err : BigNat >= 0`, `e, err_e : i32`.

use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::bignat::{BigInt, BigNat};
use crate::verdict::InconclusiveReason;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DyadicBall {
    pub m: BigInt,
    pub m_exp: i32,
    pub err: BigNat,
    pub err_exp: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DyadicWireError {
    NonCanonicalLimbs,
    NegativeZero,
    LimbOverflow,
}

fn checked_shift_diff(hi: i32, lo: i32, max_limbs: u32) -> Result<u32, InconclusiveReason> {
    let diff = (hi as i64) - (lo as i64);
    if diff < 0 {
        return Err(InconclusiveReason::LimbOverflow);
    }
    let max_bits = (max_limbs as i64) * 32;
    if diff > max_bits {
        return Err(InconclusiveReason::LimbOverflow);
    }
    Ok(diff as u32)
}

impl DyadicBall {
    pub fn is_canonical(&self) -> bool {
        self.m.is_canonical() && self.err.is_canonical()
    }

    /// Construct a `DyadicBall` from wire components, rejecting non-canonical trailing
    /// zero limbs and negative-zero (`m_neg == true` with `m_limbs.is_empty()`).
    pub fn from_wire_parts(
        m_neg: bool,
        m_limbs: Vec<u32>,
        m_exp: i32,
        err_limbs: Vec<u32>,
        err_exp: i32,
        max_limbs: u32,
    ) -> Result<Self, DyadicWireError> {
        let m_mag = match BigNat::from_canonical_limbs(m_limbs, max_limbs) {
            Ok(Some(v)) => v,
            Ok(None) => return Err(DyadicWireError::NonCanonicalLimbs),
            Err(_) => return Err(DyadicWireError::LimbOverflow),
        };
        if m_neg && m_mag.is_zero() {
            return Err(DyadicWireError::NegativeZero);
        }
        let err = match BigNat::from_canonical_limbs(err_limbs, max_limbs) {
            Ok(Some(v)) => v,
            Ok(None) => return Err(DyadicWireError::NonCanonicalLimbs),
            Err(_) => return Err(DyadicWireError::LimbOverflow),
        };
        Ok(Self {
            m: BigInt::from_parts(m_neg, m_mag),
            m_exp,
            err,
            err_exp,
        })
    }

    pub fn neg(&self) -> Self {
        Self {
            m: self.m.clone().neg(),
            m_exp: self.m_exp,
            err: self.err.clone(),
            err_exp: self.err_exp,
        }
    }

    /// Exact sum of two dyadic balls:
    ///   midpoint = m1 * 2^e1 + m2 * 2^e2
    ///   radius   = err1 * 2^re1 + err2 * 2^re2
    pub fn add(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        let m_exp = self.m_exp.min(other.m_exp);
        let s1 = checked_shift_diff(self.m_exp, m_exp, max_limbs)?;
        let s2 = checked_shift_diff(other.m_exp, m_exp, max_limbs)?;
        let m = self
            .m
            .shl(s1, max_limbs)?
            .add(&other.m.shl(s2, max_limbs)?, max_limbs)?;

        let err_exp = self.err_exp.min(other.err_exp);
        let es1 = checked_shift_diff(self.err_exp, err_exp, max_limbs)?;
        let es2 = checked_shift_diff(other.err_exp, err_exp, max_limbs)?;
        let err = self
            .err
            .shl(es1, max_limbs)?
            .add(&other.err.shl(es2, max_limbs)?, max_limbs)?;

        Ok(Self {
            m,
            m_exp,
            err,
            err_exp,
        })
    }

    pub fn sub(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        self.add(&other.neg(), max_limbs)
    }

    /// Exact sound product of two dyadic balls:
    ///   midpoint = (m1 * m2) * 2^(e1 + e2)
    ///   radius   = |m1|*err2 * 2^(e1+re2) + |m2|*err1 * 2^(e2+re1) + err1*err2 * 2^(re1+re2)
    pub fn mul(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        let m = self.m.mul(&other.m, max_limbs)?;
        let m_exp = self
            .m_exp
            .checked_add(other.m_exp)
            .ok_or(InconclusiveReason::LimbOverflow)?;

        let e_t1 = self
            .m_exp
            .checked_add(other.err_exp)
            .ok_or(InconclusiveReason::LimbOverflow)?;
        let e_t2 = other
            .m_exp
            .checked_add(self.err_exp)
            .ok_or(InconclusiveReason::LimbOverflow)?;
        let e_t3 = self
            .err_exp
            .checked_add(other.err_exp)
            .ok_or(InconclusiveReason::LimbOverflow)?;

        let t1 = self.m.mag.mul(&other.err, max_limbs)?;
        let t2 = other.m.mag.mul(&self.err, max_limbs)?;
        let t3 = self.err.mul(&other.err, max_limbs)?;

        let err_exp = e_t1.min(e_t2).min(e_t3);
        let t1s = t1.shl(checked_shift_diff(e_t1, err_exp, max_limbs)?, max_limbs)?;
        let t2s = t2.shl(checked_shift_diff(e_t2, err_exp, max_limbs)?, max_limbs)?;
        let t3s = t3.shl(checked_shift_diff(e_t3, err_exp, max_limbs)?, max_limbs)?;
        let err = t1s.add(&t2s, max_limbs)?.add(&t3s, max_limbs)?;

        Ok(Self {
            m,
            m_exp,
            err,
            err_exp,
        })
    }

    pub fn sqr(&self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        self.mul(self, max_limbs)
    }

    /// Compute exact scaled lower and upper endpoints `(lo, hi)` at common exponent `base_exp`.
    fn endpoints_at(
        &self,
        base_exp: i32,
        max_limbs: u32,
    ) -> Result<(BigInt, BigInt), InconclusiveReason> {
        let sm = checked_shift_diff(self.m_exp, base_exp, max_limbs)?;
        let se = checked_shift_diff(self.err_exp, base_exp, max_limbs)?;
        let ms = self.m.shl(sm, max_limbs)?;
        let es = BigInt::from_parts(false, self.err.shl(se, max_limbs)?);
        let lo = ms.sub(&es, max_limbs)?;
        let hi = ms.add(&es, max_limbs)?;
        Ok((lo, hi))
    }

    /// True iff EVERY x in `self` and y in `other` satisfies `x < y` (i.e. `upper(self) < lower(other)`).
    pub fn strictly_lt(&self, other: &Self, max_limbs: u32) -> Result<bool, InconclusiveReason> {
        let base_exp = self
            .m_exp
            .min(self.err_exp)
            .min(other.m_exp)
            .min(other.err_exp);
        let (_, a_hi) = self.endpoints_at(base_exp, max_limbs)?;
        let (b_lo, _) = other.endpoints_at(base_exp, max_limbs)?;
        Ok(a_hi.cmp_int(&b_lo) == Ordering::Less)
    }

    /// True iff EVERY x in `self` and y in `other` satisfies `x <= y` (i.e. `upper(self) <= lower(other)`).
    pub fn certified_le(&self, other: &Self, max_limbs: u32) -> Result<bool, InconclusiveReason> {
        let base_exp = self
            .m_exp
            .min(self.err_exp)
            .min(other.m_exp)
            .min(other.err_exp);
        let (_, a_hi) = self.endpoints_at(base_exp, max_limbs)?;
        let (b_lo, _) = other.endpoints_at(base_exp, max_limbs)?;
        Ok(a_hi.cmp_int(&b_lo) != Ordering::Greater)
    }

    /// True iff EVERY x in `self` satisfies `x > 0` (i.e. `lower(self) > 0`).
    pub fn strictly_pos(&self, max_limbs: u32) -> Result<bool, InconclusiveReason> {
        let base_exp = self.m_exp.min(self.err_exp);
        let (lo, _) = self.endpoints_at(base_exp, max_limbs)?;
        Ok(!lo.neg && !lo.mag.is_zero())
    }

    /// True iff `0` lies inside `[lower(self), upper(self)]`.
    pub fn contains_zero(&self, max_limbs: u32) -> Result<bool, InconclusiveReason> {
        let base_exp = self.m_exp.min(self.err_exp);
        let (lo, hi) = self.endpoints_at(base_exp, max_limbs)?;
        let zero = BigInt::zero();
        Ok(lo.cmp_int(&zero) != Ordering::Greater && hi.cmp_int(&zero) != Ordering::Less)
    }
}
