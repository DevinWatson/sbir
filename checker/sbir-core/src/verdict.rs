//! Deterministic verdicts and receipts for `sbir-core`.

use sbir_format::FormatError;
use sbir_inductive::IndError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RejectReason {
    Format(FormatError),
    Inductive(IndError),
    ForbiddenAxiom,
    UnknownRule,
    BadStratumOrder,
    BadPremiseKind,
    BadReference,
    PremiseMismatch,
    LevelMismatch,
    PropProjectionLeak,
    IndexedIotaRequiresIdxRule,
    PlainIotaOnIndexedRecursor,
    VmBadProgram,
    VmTypeMismatch,
    VmValueMismatch,
    BadDecl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InconclusiveReason {
    LevelBudgetExceeded,
    StepBudgetExceeded,
    LimbOverflow,
    AstDepthLimit,
    /// The input was outside what this checker decides. Used by the
    /// `lean4export` NDJSON adapter: it does not type-check definition or
    /// theorem values, so it never accepts an export (arena exit 2).
    NotTypeChecked,
    /// The input uses a construct the adapter does not support.
    Unsupported,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub core_merkle_root: [u8; 32],
    pub decl_digest: [u8; 32],
    pub steps_checked: u32,
    pub inductives_checked: u32,
    pub eval_steps_checked: u32,
    pub uses_e_eval_v1: bool,
    /// The certificate declares builtin constants (errata 1, spec §2a): the
    /// builtin interpretation is an assumption of the verdict.
    pub uses_builtins_v1: bool,
    pub uses_axioms: bool,
    pub uses_opaque: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Accept(Receipt),
    Reject { reason: RejectReason, loc: u32 },
    Inconclusive { reason: InconclusiveReason, loc: u32 },
}

impl Verdict {
    /// Official `leanprover/lean-kernel-arena` exit code convention:
    /// 0 = Accepted, 1 = Rejected, 2 = Declined / Inconclusive.
    pub fn arena_exit_code(&self) -> i32 {
        match self {
            Verdict::Accept(_) => 0,
            Verdict::Reject { .. } => 1,
            Verdict::Inconclusive { .. } => 2,
        }
    }
}
