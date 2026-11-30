#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub mod sha256;
pub mod view;
pub mod wire;

#[cfg(kani)]
mod kani_proofs;

#[cfg(feature = "alloc")]
pub mod builder;

pub use sha256::{merkle_root_12, Sha256};
pub use view::{FormatError, SbirView};
pub use wire::*;

#[cfg(feature = "alloc")]
pub use builder::SbirBuilder;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_nist_vectors() {
        // "" -> e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
        let empty = Sha256::digest(b"");
        assert_eq!(
            empty,
            [
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99,
                0x6f, 0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95,
                0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55
            ]
        );
        // "abc" -> ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
        let abc = Sha256::digest(b"abc");
        assert_eq!(
            abc,
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d,
                0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10,
                0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
            ]
        );
    }

    #[test]
    fn roundtrip_empty_and_primitives() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let _s0 = b.add_sort(l0);
        let _nat = b.add_lit_nat_u64(42);
        let _bs = b.add_lit_bitstring(13, &[0x1fff]);
        let _dy = b.add_lit_dyadic(0, &[141421356], -26, &[1], -26);
        let bytes = b.build();
        let view = SbirView::parse(&bytes).expect("valid sbir");
        assert_eq!(view.level_count(), 1);
        assert_eq!(view.node_count(), 4);
    }

    #[test]
    fn rejects_float_engine_and_tampered_merkle() {
        let mut b = SbirBuilder::new();
        b.add_engine(1, 0, 10); // exact_integer = 0 MUST be rejected
        let bytes = b.build();
        assert_eq!(
            SbirView::parse(&bytes).err(),
            Some(FormatError::ForbiddenEngine(0))
        );

        let mut b2 = SbirBuilder::new();
        let _ = b2.add_level_zero();
        let mut bytes2 = b2.build();
        bytes2[40] ^= 0x01; // flip bit in merkle root
        assert_eq!(
            SbirView::parse(&bytes2).err(),
            Some(FormatError::MerkleRootMismatch)
        );
    }
}
