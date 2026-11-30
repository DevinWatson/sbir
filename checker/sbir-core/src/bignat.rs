//! Exact canonical limbed integers (`BigNat`, `BigInt`) and fixed-width `BitString`
//! with strict `max_limbs` overflow guards (overflow -> `InconclusiveReason::LimbOverflow`).

use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::verdict::InconclusiveReason;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigNat {
    /// Canonical little-endian `u32` limbs (no trailing zero limb).
    pub limbs: Vec<u32>,
}

impl BigNat {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else if v <= u32::MAX as u64 {
            Self {
                limbs: vec![v as u32],
            }
        } else {
            Self {
                limbs: vec![v as u32, (v >> 32) as u32],
            }
        }
    }

    pub fn from_limbs(mut limbs: Vec<u32>, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        if limbs.len() > max_limbs as usize {
            return Err(InconclusiveReason::LimbOverflow);
        }
        Ok(Self { limbs })
    }

    /// Construct a `BigNat` from wire limbs, rejecting non-canonical trailing zero limbs (`None`)
    /// and returning `Err(LimbOverflow)` if `limbs.len() > max_limbs`.
    pub fn from_canonical_limbs(
        limbs: Vec<u32>,
        max_limbs: u32,
    ) -> Result<Option<Self>, InconclusiveReason> {
        if limbs.last() == Some(&0) {
            return Ok(None);
        }
        if limbs.len() > max_limbs as usize {
            return Err(InconclusiveReason::LimbOverflow);
        }
        Ok(Some(Self { limbs }))
    }

    pub fn is_canonical(&self) -> bool {
        self.limbs.last() != Some(&0)
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn bit_len(&self) -> u32 {
        if let Some(&hi) = self.limbs.last() {
            ((self.limbs.len() as u32).saturating_sub(1))
                .saturating_mul(32)
                .saturating_add(32 - hi.leading_zeros())
        } else {
            0
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0] as u64),
            2 => Some((self.limbs[0] as u64) | ((self.limbs[1] as u64) << 32)),
            _ => None,
        }
    }

    pub fn cmp_nat(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for i in (0..self.limbs.len()).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    pub fn add(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = self.limbs.get(i).copied().unwrap_or(0) as u64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as u64;
            let sum = a + b + carry;
            out.push(sum as u32);
            carry = sum >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        Self::from_limbs(out, max_limbs)
    }

    /// Truncating subtraction (`a - b` if `a >= b`, else `0`).
    pub fn sub_trunc(&self, other: &Self) -> Self {
        if self.cmp_nat(other) != Ordering::Greater {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for (i, &a_limb) in self.limbs.iter().enumerate() {
            let a = a_limb as i64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self { limbs: out }
    }

    pub fn mul(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        let need = self.limbs.len() + other.limbs.len();
        if need > (max_limbs as usize) + 1 {
            return Err(InconclusiveReason::LimbOverflow);
        }
        let mut out = vec![0u32; need];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let prod = (a as u64) * (b as u64) + (out[i + j] as u64) + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + other.limbs.len()] = carry as u32;
        }
        Self::from_limbs(out, max_limbs)
    }

    pub fn shl(&self, bits: u32, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        if self.is_zero() || bits == 0 {
            return Ok(self.clone());
        }
        let max_bits = max_limbs.saturating_mul(32);
        if self.bit_len().saturating_add(bits) > max_bits {
            return Err(InconclusiveReason::LimbOverflow);
        }
        let word_shift = (bits / 32) as usize;
        let bit_shift = bits % 32;
        let mut out = vec![0u32; self.limbs.len() + word_shift + 1];
        if bit_shift == 0 {
            out[word_shift..word_shift + self.limbs.len()].copy_from_slice(&self.limbs);
        } else {
            let mut carry = 0u32;
            for (i, &w) in self.limbs.iter().enumerate() {
                out[word_shift + i] = (w << bit_shift) | carry;
                carry = w >> (32 - bit_shift);
            }
            out[word_shift + self.limbs.len()] = carry;
        }
        Self::from_limbs(out, max_limbs)
    }

    // Index arithmetic over two slices (word_shift + i, + 1) reads clearer than
    // iterators here; kept as is in the trusted core (clippy, MSRV 1.85).
    #[allow(clippy::needless_range_loop)]
    pub fn shr(&self, bits: u32) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = (bits / 32) as usize;
        if word_shift >= self.limbs.len() {
            return Self::zero();
        }
        let bit_shift = bits % 32;
        let rem = self.limbs.len() - word_shift;
        let mut out = vec![0u32; rem];
        if bit_shift == 0 {
            out.copy_from_slice(&self.limbs[word_shift..]);
        } else {
            for i in 0..rem {
                let lo = self.limbs[word_shift + i] >> bit_shift;
                let hi = if word_shift + i + 1 < self.limbs.len() {
                    self.limbs[word_shift + i + 1] << (32 - bit_shift)
                } else {
                    0
                };
                out[i] = lo | hi;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self { limbs: out }
    }

    /// Exact Euclidean division returning `(q, r)`. Follows Lean total semantics: `x / 0 = 0, x % 0 = x`.
    pub fn div_rem(&self, divisor: &Self, max_limbs: u32) -> Result<(Self, Self), InconclusiveReason> {
        if divisor.is_zero() {
            return Ok((Self::zero(), self.clone()));
        }
        match self.cmp_nat(divisor) {
            Ordering::Less => return Ok((Self::zero(), self.clone())),
            Ordering::Equal => return Ok((Self::from_u64(1), Self::zero())),
            Ordering::Greater => {}
        }
        let mut q = Self::zero();
        let mut r = Self::zero();
        let total_bits = self.bit_len();
        for bit_idx in (0..total_bits).rev() {
            r = r.shl(1, max_limbs)?;
            let word = self.limbs[(bit_idx / 32) as usize];
            if ((word >> (bit_idx % 32)) & 1) != 0 {
                if r.limbs.is_empty() {
                    r.limbs.push(1);
                } else {
                    r.limbs[0] |= 1;
                }
            }
            if r.cmp_nat(divisor) != Ordering::Less {
                r = r.sub_trunc(divisor);
                let qw = (bit_idx / 32) as usize;
                if q.limbs.len() <= qw {
                    q.limbs.resize(qw + 1, 0);
                }
                q.limbs[qw] |= 1u32 << (bit_idx % 32);
            }
        }
        Ok((Self::from_limbs(q.limbs, max_limbs)?, r))
    }

    /// Witness-checked Euclidean division predicate:
    /// `b != 0 && r < b && a == b * q + r` with canonical inputs and zero overflow/panics.
    pub fn verify_divmod(a: &Self, b: &Self, q: &Self, r: &Self) -> bool {
        if !a.is_canonical() || !b.is_canonical() || !q.is_canonical() || !r.is_canonical() {
            return false;
        }
        if b.is_zero() || r.cmp_nat(b) != Ordering::Less {
            return false;
        }
        if q.is_zero() {
            return a == r;
        }
        let min_prod_bits = b
            .bit_len()
            .saturating_add(q.bit_len())
            .saturating_sub(1);
        if min_prod_bits > a.bit_len() {
            return false;
        }
        let cap = (a.limbs.len() as u32).saturating_add(2);
        let Ok(bq) = b.mul(q, cap) else {
            return false;
        };
        let Ok(lhs) = bq.add(r, cap) else {
            return false;
        };
        &lhs == a
    }

    pub fn pow(&self, exp: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        if exp.is_zero() {
            return Ok(Self::from_u64(1));
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        if self.limbs.len() == 1 && self.limbs[0] == 1 {
            return Ok(Self::from_u64(1));
        }
        let Some(mut e) = exp.to_u64() else {
            return Err(InconclusiveReason::LimbOverflow);
        };
        if e > (1u64 << 24) {
            return Err(InconclusiveReason::LimbOverflow);
        }
        let mut base = self.clone();
        let mut acc = Self::from_u64(1);
        while e > 0 {
            if (e & 1) != 0 {
                acc = acc.mul(&base, max_limbs)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base, max_limbs)?;
            }
        }
        Ok(acc)
    }

    pub fn gcd(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b, max_limbs)?;
            a = b;
            b = r;
        }
        Ok(a)
    }

    pub fn bit_and(&self, other: &Self) -> Self {
        let n = self.limbs.len().min(other.limbs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(self.limbs[i] & other.limbs[i]);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self { limbs: out }
    }

    pub fn bit_or(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self.limbs.get(i).copied().unwrap_or(0);
            let b = other.limbs.get(i).copied().unwrap_or(0);
            out.push(a | b);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self { limbs: out }
    }

    pub fn bit_xor(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self.limbs.get(i).copied().unwrap_or(0);
            let b = other.limbs.get(i).copied().unwrap_or(0);
            out.push(a ^ b);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self { limbs: out }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    /// `true` if strictly negative; always `false` when `mag.is_zero()`.
    pub neg: bool,
    pub mag: BigNat,
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            mag: BigNat::zero(),
        }
    }

    pub fn from_parts(neg: bool, mag: BigNat) -> Self {
        if mag.is_zero() {
            Self::zero()
        } else {
            Self { neg, mag }
        }
    }

    pub fn is_canonical(&self) -> bool {
        self.mag.is_canonical() && !(self.mag.is_zero() && self.neg)
    }

    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Self {
        Self::from_parts(!self.neg, self.mag)
    }

    pub fn cmp_int(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp_nat(&other.mag),
            (true, true) => other.mag.cmp_nat(&self.mag),
        }
    }

    pub fn add(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        if self.neg == other.neg {
            Ok(Self::from_parts(self.neg, self.mag.add(&other.mag, max_limbs)?))
        } else {
            match self.mag.cmp_nat(&other.mag) {
                Ordering::Equal => Ok(Self::zero()),
                Ordering::Greater => Ok(Self::from_parts(self.neg, self.mag.sub_trunc(&other.mag))),
                Ordering::Less => Ok(Self::from_parts(other.neg, other.mag.sub_trunc(&self.mag))),
            }
        }
    }

    pub fn sub(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        self.add(&other.clone().neg(), max_limbs)
    }

    pub fn mul(&self, other: &Self, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        let mag = self.mag.mul(&other.mag, max_limbs)?;
        Ok(Self::from_parts(self.neg ^ other.neg, mag))
    }

    pub fn shl(&self, bits: u32, max_limbs: u32) -> Result<Self, InconclusiveReason> {
        Ok(Self::from_parts(self.neg, self.mag.shl(bits, max_limbs)?))
    }
}

/// Exact canonical fixed-width bit string (`BitVec bit_len`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitString {
    pub bit_len: u32,
    /// Exactly `bit_len.div_ceil(32)` words, high unused bits masked to 0.
    pub words: Vec<u32>,
}

impl BitString {
    pub fn from_words(bit_len: u32, mut words: Vec<u32>) -> Self {
        let need = bit_len.div_ceil(32) as usize;
        words.resize(need, 0);
        let rem = bit_len % 32;
        if rem != 0 && need > 0 {
            words[need - 1] &= (1u32 << rem) - 1;
        }
        Self { bit_len, words }
    }

    pub fn bit_and(&self, other: &Self) -> Option<Self> {
        if self.bit_len != other.bit_len {
            return None;
        }
        let words = self
            .words
            .iter()
            .zip(&other.words)
            .map(|(&a, &b)| a & b)
            .collect();
        Some(Self::from_words(self.bit_len, words))
    }

    pub fn bit_or(&self, other: &Self) -> Option<Self> {
        if self.bit_len != other.bit_len {
            return None;
        }
        let words = self
            .words
            .iter()
            .zip(&other.words)
            .map(|(&a, &b)| a | b)
            .collect();
        Some(Self::from_words(self.bit_len, words))
    }

    pub fn bit_xor(&self, other: &Self) -> Option<Self> {
        if self.bit_len != other.bit_len {
            return None;
        }
        let words = self
            .words
            .iter()
            .zip(&other.words)
            .map(|(&a, &b)| a ^ b)
            .collect();
        Some(Self::from_words(self.bit_len, words))
    }

    pub fn bit_not(&self) -> Self {
        let words = self.words.iter().map(|&a| !a).collect();
        Self::from_words(self.bit_len, words)
    }

    pub fn add_mod(&self, other: &Self) -> Option<Self> {
        if self.bit_len != other.bit_len {
            return None;
        }
        let mut out = Vec::with_capacity(self.words.len());
        let mut carry = 0u64;
        for (&a, &b) in self.words.iter().zip(&other.words) {
            let s = (a as u64) + (b as u64) + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        Some(Self::from_words(self.bit_len, out))
    }

    pub fn mul_mod(&self, other: &Self) -> Option<Self> {
        if self.bit_len != other.bit_len {
            return None;
        }
        let n = self.words.len();
        let mut out = vec![0u32; n];
        for i in 0..n {
            let mut carry = 0u64;
            for j in 0..(n - i) {
                let p = (self.words[i] as u64) * (other.words[j] as u64) + (out[i + j] as u64) + carry;
                out[i + j] = p as u32;
                carry = p >> 32;
            }
        }
        Some(Self::from_words(self.bit_len, out))
    }

    /// Exact carry-less polynomial multiplication over GF(2)[x] mod x^{bit_len}.
    pub fn clmul_mod(&self, other: &Self) -> Option<Self> {
        if self.bit_len != other.bit_len {
            return None;
        }
        let n = self.words.len();
        let mut out = vec![0u32; n];
        for bit_a in 0..self.bit_len {
            if ((self.words[(bit_a / 32) as usize] >> (bit_a % 32)) & 1) == 0 {
                continue;
            }
            // XOR `other << bit_a` into `out` (truncated to `bit_len`).
            let ws = (bit_a / 32) as usize;
            let bs = bit_a % 32;
            for (j, &w) in other.words.iter().enumerate() {
                let dst = j + ws;
                if dst >= n {
                    break;
                }
                out[dst] ^= w << bs;
                if bs != 0 && dst + 1 < n {
                    out[dst + 1] ^= w >> (32 - bs);
                }
            }
        }
        Some(Self::from_words(self.bit_len, out))
    }

    pub fn shl(&self, shift: u32) -> Self {
        if shift >= self.bit_len {
            return Self::from_words(self.bit_len, Vec::new());
        }
        let n = self.words.len();
        let ws = (shift / 32) as usize;
        let bs = shift % 32;
        let mut out = vec![0u32; n];
        for i in 0..n {
            if i + ws >= n {
                break;
            }
            let w = self.words[i];
            out[i + ws] |= w << bs;
            if bs != 0 && i + ws + 1 < n {
                out[i + ws + 1] |= w >> (32 - bs);
            }
        }
        Self::from_words(self.bit_len, out)
    }

    pub fn shr(&self, shift: u32) -> Self {
        if shift >= self.bit_len {
            return Self::from_words(self.bit_len, Vec::new());
        }
        let n = self.words.len();
        let ws = (shift / 32) as usize;
        let bs = shift % 32;
        let mut out = vec![0u32; n];
        for i in ws..n {
            let lo = self.words[i] >> bs;
            let hi = if bs != 0 && i + 1 < n {
                self.words[i + 1] << (32 - bs)
            } else {
                0
            };
            out[i - ws] = lo | hi;
        }
        Self::from_words(self.bit_len, out)
    }
}
