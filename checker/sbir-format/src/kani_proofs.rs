//! Kani bounded model checking harnesses for `sbir-format` (`#![no_std]`, `#![forbid(unsafe_code)]`).

use crate::sha256::Sha256;
use crate::view::{FormatError, SbirView};
use crate::wire::{
    Header, SectionEntry, DIR_END, HEADER_SIZE, MAGIC, SECTION_COUNT, SECTION_ENTRY_SIZE,
    SECTION_RECORD_SIZES, VERSION,
};

#[kani::proof]
#[kani::unwind(10)]
fn kani_header_parse_panic_free() {
    let mut buf: [u8; HEADER_SIZE] = kani::any();
    let trunc_len: usize = kani::any();
    kani::assume(trunc_len < HEADER_SIZE);
    assert!(SbirView::parse_header(&buf[..trunc_len]).is_err());

    // Arbitrary 128-byte buffer must never panic
    let _ = SbirView::parse_header(&buf);

    // Valid magic/version/section_count with arbitrary budgets/flags must never panic
    buf[0..8].copy_from_slice(&MAGIC);
    buf[8..12].copy_from_slice(&VERSION.to_le_bytes());
    buf[16..20].copy_from_slice(&(SECTION_COUNT as u32).to_le_bytes());
    let _ = SbirView::parse_header(&buf);
}

#[kani::proof]
#[kani::unwind(2)]
fn kani_parse_structural_truncated_panic_free() {
    let buf: [u8; DIR_END] = kani::any();
    let trunc_len: usize = kani::any();
    kani::assume(trunc_len < DIR_END);
    assert!(matches!(
        SbirView::parse_structural(&buf[..trunc_len]),
        Err(FormatError::Truncated)
    ));
}

#[kani::proof]
#[kani::unwind(12)]
fn kani_parse_structural_symbolic_sec0_bounds_panic_free() {
    let mut buf = [0u8; DIR_END];

    // Concrete valid header
    buf[0..8].copy_from_slice(&MAGIC);
    buf[8..12].copy_from_slice(&VERSION.to_le_bytes());
    buf[16..20].copy_from_slice(&(SECTION_COUNT as u32).to_le_bytes());
    buf[20..24].copy_from_slice(&100u32.to_le_bytes());
    buf[24..28].copy_from_slice(&16u32.to_le_bytes());
    buf[28..32].copy_from_slice(&64u32.to_le_bytes());
    buf[32..36].copy_from_slice(&64u32.to_le_bytes());

    // Concrete valid sections 1..SECTION_COUNT (empty, offset = DIR_END)
    let mut i = 1usize;
    while i < SECTION_COUNT {
        let base = HEADER_SIZE + i * SECTION_ENTRY_SIZE;
        buf[base..base + 4].copy_from_slice(&(i as u32).to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&SECTION_RECORD_SIZES[i].to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&(DIR_END as u64).to_le_bytes());
        i += 1;
    }

    // Fully symbolic section 0 fields (checked_mul / checked_add / alignment / overflow / bounds)
    let kind: u32 = kani::any();
    let rec_sz: u32 = kani::any();
    let rec_cnt: u32 = kani::any();
    let flags: u32 = kani::any();
    let off: u64 = kani::any();
    let blen: u64 = kani::any();
    let base = HEADER_SIZE;
    buf[base..base + 4].copy_from_slice(&kind.to_le_bytes());
    buf[base + 4..base + 8].copy_from_slice(&rec_sz.to_le_bytes());
    buf[base + 8..base + 12].copy_from_slice(&rec_cnt.to_le_bytes());
    buf[base + 12..base + 16].copy_from_slice(&flags.to_le_bytes());
    buf[base + 16..base + 24].copy_from_slice(&off.to_le_bytes());
    buf[base + 24..base + 32].copy_from_slice(&blen.to_le_bytes());

    let _ = SbirView::parse_structural(&buf);
}

#[kani::proof]
#[kani::unwind(66)]
fn kani_sha256_panic_free() {
    let data = [0xA5u8; 64];
    let d1 = Sha256::digest(&data);
    assert_eq!(d1.len(), 32);
}

const EMPTY_SHA256: [u8; 32] = [
    227, 176, 196, 66, 152, 252, 28, 20, 154, 251, 244, 200, 153, 111, 185, 36, 39, 174, 65, 228,
    100, 155, 147, 76, 164, 149, 153, 27, 120, 82, 184, 85,
];

const EMPTY_DIR_MERKLE_ROOT: [u8; 32] = [
    190, 9, 232, 126, 185, 75, 139, 5, 97, 218, 14, 84, 4, 79, 159, 176, 21, 132, 18, 207, 160,
    162, 95, 78, 183, 248, 203, 2, 37, 179, 29, 147,
];

fn make_concrete_view<'a>(bytes: &'a [u8], sec0_count: u32) -> SbirView<'a> {
    let header = Header {
        version: VERSION,
        flags: 0,
        section_count: SECTION_COUNT as u32,
        step_budget: 100,
        max_limbs: 16,
        level_budget: 64,
        max_ctx_depth: 64,
        core_merkle_root: EMPTY_DIR_MERKLE_ROOT,
        decl_digest: [0u8; 32],
    };
    let mut sections = [SectionEntry {
        kind: 0,
        record_size: 0,
        record_count: 0,
        flags: 0,
        offset: 0,
        byte_len: 0,
        sha256: EMPTY_SHA256,
    }; SECTION_COUNT];
    let mut off = DIR_END as u64;
    let mut i = 0usize;
    while i < SECTION_COUNT {
        let rec_sz = SECTION_RECORD_SIZES[i];
        let rec_cnt = if i == 0 { sec0_count } else { 0 };
        let blen = (rec_cnt as u64) * (rec_sz as u64);
        sections[i] = SectionEntry {
            kind: i as u32,
            record_size: rec_sz,
            record_count: rec_cnt,
            flags: 0,
            offset: off,
            byte_len: blen,
            sha256: EMPTY_SHA256,
        };
        off = (off + blen + 15) & !15;
        i += 1;
    }
    SbirView {
        bytes,
        header,
        sections,
    }
}

#[kani::proof]
#[kani::unwind(66)]
fn kani_verify_merkle_section0_mismatch_panic_free() {
    let buf = [0u8; DIR_END];
    let mut view = make_concrete_view(&buf, 0);
    // Concrete mismatched section 0 digest so symex verifies Leaf 0 & section 0 hashing tractably in CI.
    view.sections[0].sha256 = [0u8; 32];

    assert_eq!(
        view.verify_merkle(),
        Err(FormatError::SectionHashMismatch(0))
    );
}

#[kani::proof]
#[kani::unwind(17)]
fn kani_validate_internals_symbolic_level_record() {
    let mut buf = [0u8; DIR_END + 16];
    let rec: [u8; 16] = kani::any();
    buf[DIR_END..DIR_END + 16].copy_from_slice(&rec);

    // Exhaustively check all 2^128 possible 1-record LEVELS payloads for panic-freedom
    // and structural tag soundness without bit-blasting SHA-256.
    let view = make_concrete_view(&buf, 1);
    let res = view.validate_internals();
    if res.is_ok() {
        let tag = rec[0];
        assert!(tag == 0 || tag == 4);
    }
}
