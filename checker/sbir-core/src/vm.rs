//! Deterministic `SBIR_EXACT_VM_V1` evaluator for closed exact integer, bit-string,
//! and dyadic-ball computations (`E_EVAL`). Zero floating-point operations.

use alloc::vec::Vec;
use core::cmp::Ordering;

use sbir_format::*;

use crate::bignat::{BigInt, BigNat, BitString};
use crate::dyadic::DyadicBall;
use crate::verdict::{InconclusiveReason, RejectReason};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VmVal {
    Int(BigInt),
    Bits(BitString),
    Dyadic(DyadicBall),
    Bool(bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmErr {
    Reject(RejectReason),
    Inconclusive(InconclusiveReason),
}

impl From<InconclusiveReason> for VmErr {
    fn from(r: InconclusiveReason) -> Self {
        VmErr::Inconclusive(r)
    }
}

fn load_limbs(view: &SbirView<'_>, off: u32, len: u32, max_limbs: u32) -> Result<BigNat, VmErr> {
    if len > max_limbs {
        return Err(VmErr::Inconclusive(InconclusiveReason::LimbOverflow));
    }
    let end = off
        .checked_add(len)
        .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?;
    if end > view.limb_count() {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    let mut words = Vec::with_capacity(len as usize);
    for i in 0..len {
        words.push(
            view.limb(off + i)
                .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?,
        );
    }
    BigNat::from_limbs(words, max_limbs).map_err(VmErr::from)
}

fn load_bitstring(view: &SbirView<'_>, bs_id: u32) -> Result<BitString, VmErr> {
    let bs = view
        .bitstring(bs_id)
        .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?;
    let words_len = bs.bit_len.div_ceil(32);
    let mut words = Vec::with_capacity(words_len as usize);
    for i in 0..words_len {
        words.push(
            view.limb(bs.word_off + i)
                .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?,
        );
    }
    Ok(BitString::from_words(bs.bit_len, words))
}

fn load_dyadic(view: &SbirView<'_>, dy_id: u32, max_limbs: u32) -> Result<DyadicBall, VmErr> {
    let dy = view
        .dyadic(dy_id)
        .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?;
    let m_mag = load_limbs(view, dy.m_limb_off, dy.m_limb_len, max_limbs)?;
    let err = load_limbs(view, dy.err_limb_off, dy.err_limb_len, max_limbs)?;
    Ok(DyadicBall {
        m: BigInt::from_parts(dy.m_sign == 1, m_mag),
        m_exp: dy.m_exp,
        err,
        err_exp: dy.err_exp,
    })
}

/// Execute `VM_CODE[pc_start .. pc_start + pc_len)` under deterministic step budget `step_limit`.
pub fn eval_vm_slice(
    view: &SbirView<'_>,
    pc_start: u32,
    pc_len: u32,
    step_limit: u32,
) -> Result<VmVal, VmErr> {
    if pc_len == 0 {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    let pc_end = pc_start
        .checked_add(pc_len)
        .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?;
    if pc_end > view.vm_count() {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    let max_limbs = view.header.max_limbs;
    let mut regs: Vec<VmVal> = Vec::with_capacity(pc_len as usize);
    let mut steps = 0u32;

    for local_pc in 0..pc_len {
        steps = steps.saturating_add(1);
        if steps > step_limit {
            return Err(VmErr::Inconclusive(InconclusiveReason::StepBudgetExceeded));
        }
        let ins = view
            .vm_instr(pc_start + local_pc)
            .ok_or(VmErr::Reject(RejectReason::VmBadProgram))?;
        if ins.dst != local_pc {
            return Err(VmErr::Reject(RejectReason::VmBadProgram));
        }

        let val = match ins.opcode {
            VM_LOAD_NAT => {
                let n = load_limbs(view, ins.src0, ins.src1, max_limbs)?;
                VmVal::Int(BigInt::from_parts(false, n))
            }
            VM_LOAD_NEG_INT => {
                if ins.src1 == 0 {
                    return Err(VmErr::Reject(RejectReason::VmBadProgram));
                }
                let n = load_limbs(view, ins.src0, ins.src1, max_limbs)?;
                if n.is_zero() {
                    return Err(VmErr::Reject(RejectReason::VmBadProgram));
                }
                VmVal::Int(BigInt::from_parts(true, n))
            }
            VM_LOAD_BS => VmVal::Bits(load_bitstring(view, ins.src0)?),
            VM_LOAD_DYADIC => VmVal::Dyadic(load_dyadic(view, ins.src0, max_limbs)?),

            VM_INT_ADD | VM_INT_SUB | VM_INT_MUL | VM_INT_DIV | VM_INT_MOD | VM_INT_POW
            | VM_INT_GCD | VM_INT_EQ | VM_INT_LT | VM_INT_LE => {
                let (a, b) = get_two_ints(&regs, local_pc, ins.src0, ins.src1)?;
                match ins.opcode {
                    VM_INT_ADD => VmVal::Int(a.add(b, max_limbs)?),
                    VM_INT_SUB => VmVal::Int(a.sub(b, max_limbs)?),
                    VM_INT_MUL => VmVal::Int(a.mul(b, max_limbs)?),
                    VM_INT_DIV => {
                        if a.neg || b.neg {
                            return Err(VmErr::Reject(RejectReason::VmTypeMismatch));
                        }
                        let (q, _) = a.mag.div_rem(&b.mag, max_limbs)?;
                        VmVal::Int(BigInt::from_parts(false, q))
                    }
                    VM_INT_MOD => {
                        if a.neg || b.neg {
                            return Err(VmErr::Reject(RejectReason::VmTypeMismatch));
                        }
                        let (_, r) = a.mag.div_rem(&b.mag, max_limbs)?;
                        VmVal::Int(BigInt::from_parts(false, r))
                    }
                    VM_INT_POW => {
                        if b.neg {
                            return Err(VmErr::Reject(RejectReason::VmTypeMismatch));
                        }
                        let mag = a.mag.pow(&b.mag, max_limbs)?;
                        let odd = b.mag.limbs.first().copied().unwrap_or(0) & 1 == 1;
                        VmVal::Int(BigInt::from_parts(a.neg && odd, mag))
                    }
                    VM_INT_GCD => {
                        let g = a.mag.gcd(&b.mag, max_limbs)?;
                        VmVal::Int(BigInt::from_parts(false, g))
                    }
                    VM_INT_EQ => VmVal::Bool(a == b),
                    VM_INT_LT => VmVal::Bool(a.cmp_int(b) == Ordering::Less),
                    VM_INT_LE => VmVal::Bool(a.cmp_int(b) != Ordering::Greater),
                    _ => unreachable!(),
                }
            }

            VM_BV_NOT => {
                let a = get_bits(&regs, local_pc, ins.src0)?;
                VmVal::Bits(a.bit_not())
            }
            VM_BV_SHL => {
                let a = get_bits(&regs, local_pc, ins.src0)?;
                VmVal::Bits(a.shl(ins.src1))
            }
            VM_BV_SHR => {
                let a = get_bits(&regs, local_pc, ins.src0)?;
                VmVal::Bits(a.shr(ins.src1))
            }
            VM_BV_AND | VM_BV_OR | VM_BV_XOR | VM_BV_ADD | VM_BV_MUL | VM_BV_CLMUL | VM_BV_EQ => {
                let a = get_bits(&regs, local_pc, ins.src0)?;
                let b = get_bits(&regs, local_pc, ins.src1)?;
                match ins.opcode {
                    VM_BV_AND => VmVal::Bits(
                        a.bit_and(b)
                            .ok_or(VmErr::Reject(RejectReason::VmTypeMismatch))?,
                    ),
                    VM_BV_OR => VmVal::Bits(
                        a.bit_or(b)
                            .ok_or(VmErr::Reject(RejectReason::VmTypeMismatch))?,
                    ),
                    VM_BV_XOR => VmVal::Bits(
                        a.bit_xor(b)
                            .ok_or(VmErr::Reject(RejectReason::VmTypeMismatch))?,
                    ),
                    VM_BV_ADD => VmVal::Bits(
                        a.add_mod(b)
                            .ok_or(VmErr::Reject(RejectReason::VmTypeMismatch))?,
                    ),
                    VM_BV_MUL => VmVal::Bits(
                        a.mul_mod(b)
                            .ok_or(VmErr::Reject(RejectReason::VmTypeMismatch))?,
                    ),
                    VM_BV_CLMUL => VmVal::Bits(
                        a.clmul_mod(b)
                            .ok_or(VmErr::Reject(RejectReason::VmTypeMismatch))?,
                    ),
                    VM_BV_EQ => {
                        if a.bit_len != b.bit_len {
                            return Err(VmErr::Reject(RejectReason::VmTypeMismatch));
                        }
                        VmVal::Bool(a == b)
                    }
                    _ => unreachable!(),
                }
            }

            VM_DY_SQR => {
                let a = get_dyadic(&regs, local_pc, ins.src0)?;
                VmVal::Dyadic(a.sqr(max_limbs)?)
            }
            VM_DY_NEG => {
                let a = get_dyadic(&regs, local_pc, ins.src0)?;
                VmVal::Dyadic(a.neg())
            }
            VM_DY_STRICT_POS => {
                let a = get_dyadic(&regs, local_pc, ins.src0)?;
                VmVal::Bool(a.strictly_pos(max_limbs)?)
            }
            VM_DY_CONTAINS_ZERO => {
                let a = get_dyadic(&regs, local_pc, ins.src0)?;
                VmVal::Bool(a.contains_zero(max_limbs)?)
            }
            VM_DY_ADD | VM_DY_SUB | VM_DY_MUL | VM_DY_LT | VM_DY_LE => {
                let a = get_dyadic(&regs, local_pc, ins.src0)?;
                let b = get_dyadic(&regs, local_pc, ins.src1)?;
                match ins.opcode {
                    VM_DY_ADD => VmVal::Dyadic(a.add(b, max_limbs)?),
                    VM_DY_SUB => VmVal::Dyadic(a.sub(b, max_limbs)?),
                    VM_DY_MUL => VmVal::Dyadic(a.mul(b, max_limbs)?),
                    VM_DY_LT => VmVal::Bool(a.strictly_lt(b, max_limbs)?),
                    VM_DY_LE => VmVal::Bool(a.certified_le(b, max_limbs)?),
                    _ => unreachable!(),
                }
            }

            VM_BOOL_NOT => {
                let a = get_bool(&regs, local_pc, ins.src0)?;
                VmVal::Bool(!a)
            }
            VM_BOOL_AND => {
                let a = get_bool(&regs, local_pc, ins.src0)?;
                let b = get_bool(&regs, local_pc, ins.src1)?;
                VmVal::Bool(a && b)
            }
            VM_BOOL_OR => {
                let a = get_bool(&regs, local_pc, ins.src0)?;
                let b = get_bool(&regs, local_pc, ins.src1)?;
                VmVal::Bool(a || b)
            }
            _ => return Err(VmErr::Reject(RejectReason::VmBadProgram)),
        };

        regs.push(val);
    }

    regs.pop()
        .ok_or(VmErr::Reject(RejectReason::VmBadProgram))
}

fn get_two_ints(
    regs: &[VmVal],
    local_pc: u32,
    s0: u32,
    s1: u32,
) -> Result<(&BigInt, &BigInt), VmErr> {
    if s0 >= local_pc || s1 >= local_pc {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    match (&regs[s0 as usize], &regs[s1 as usize]) {
        (VmVal::Int(a), VmVal::Int(b)) => Ok((a, b)),
        _ => Err(VmErr::Reject(RejectReason::VmTypeMismatch)),
    }
}

fn get_bits(regs: &[VmVal], local_pc: u32, s: u32) -> Result<&BitString, VmErr> {
    if s >= local_pc {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    match &regs[s as usize] {
        VmVal::Bits(b) => Ok(b),
        _ => Err(VmErr::Reject(RejectReason::VmTypeMismatch)),
    }
}

fn get_dyadic(regs: &[VmVal], local_pc: u32, s: u32) -> Result<&DyadicBall, VmErr> {
    if s >= local_pc {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    match &regs[s as usize] {
        VmVal::Dyadic(d) => Ok(d),
        _ => Err(VmErr::Reject(RejectReason::VmTypeMismatch)),
    }
}

fn get_bool(regs: &[VmVal], local_pc: u32, s: u32) -> Result<bool, VmErr> {
    if s >= local_pc {
        return Err(VmErr::Reject(RejectReason::VmBadProgram));
    }
    match regs[s as usize] {
        VmVal::Bool(b) => Ok(b),
        _ => Err(VmErr::Reject(RejectReason::VmTypeMismatch)),
    }
}

/// Compare the VM's computed output against the expected literal node in `NODES`.
/// For `VmVal::Bool(b)`, `rhs_node` must be `NODE_LIT_NAT` with value `1` (true) or `0` (false).
pub fn vm_val_matches_node(view: &SbirView<'_>, val: &VmVal, rhs_node: u32) -> Result<bool, VmErr> {
    let n = view
        .node(rhs_node)
        .ok_or(VmErr::Reject(RejectReason::BadReference))?;
    match (val, n.tag) {
        (VmVal::Int(v), NODE_LIT_NAT) => {
            if v.neg {
                return Ok(false);
            }
            let rhs = load_limbs(view, n.a, n.b, view.header.max_limbs)?;
            Ok(v.mag == rhs)
        }
        (VmVal::Bool(b), NODE_LIT_NAT) => {
            let rhs = load_limbs(view, n.a, n.b, view.header.max_limbs)?;
            Ok(rhs == BigNat::from_u64(if *b { 1 } else { 0 }))
        }
        (VmVal::Bits(bs), NODE_LIT_BITSTRING) => {
            let rhs = load_bitstring(view, n.a)?;
            Ok(*bs == rhs)
        }
        (VmVal::Dyadic(dy), NODE_LIT_DYADIC) => {
            let rhs = load_dyadic(view, n.a, view.header.max_limbs)?;
            Ok(*dy == rhs)
        }
        _ => Ok(false),
    }
}
