// Compiler:
//
// Run-time:
//   status: 0

// `f16b` values are bfloat16 scalars in the backend: they go through bitcasts, constants,
// by-value arguments and returns. A backend that maps them to the wrong GCC type changes the bits.

#![feature(cfg_target_has_reliable_f16b, f16b)]
#![allow(internal_features)]

#[cfg(target_has_reliable_f16b)]
mod bfloat16 {
    use std::hint::black_box;
    use std::num::f16b;

    static VALUES: [f16b; 4] = [
        f16b::from_bits(0x3f80),
        f16b::from_bits(0xc148),
        f16b::from_bits(0x7f80),
        f16b::from_bits(0x0001),
    ];

    #[inline(never)]
    fn identity(value: f16b) -> f16b {
        value
    }

    #[inline(never)]
    fn larger(left: f16b, right: f16b) -> f16b {
        if left > right { left } else { right }
    }

    #[inline(never)]
    fn swap(pair: (f16b, f16b)) -> (f16b, f16b) {
        (pair.1, pair.0)
    }

    pub fn run() {
        let bits = [0x3f80, 0xc148, 0x7f80, 0x0001];
        for (value, expected) in VALUES.iter().zip(bits) {
            assert_eq!(value.to_bits(), expected);
            assert_eq!(identity(black_box(*value)).to_bits(), expected);
        }

        let one = black_box(f16b::from_bits(0x3f80));
        let minus_twelve_and_a_half = black_box(f16b::from_bits(0xc148));
        assert_eq!(f32::from(one), 1.0);
        assert_eq!(f32::from(minus_twelve_and_a_half), -12.5);
        assert_eq!(f32::from(VALUES[2]), f32::INFINITY);
        assert_eq!(f32::from(VALUES[3]), f32::from_bits(0x0001_0000));

        assert!(minus_twelve_and_a_half < one);
        assert_eq!(larger(one, minus_twelve_and_a_half).to_bits(), 0x3f80);

        let nan = black_box(f16b::from_bits(0x7fc1));
        assert!(nan != nan);
        assert_eq!(identity(nan).to_bits(), 0x7fc1);

        let (first, second) = swap(black_box((one, minus_twelve_and_a_half)));
        assert_eq!((first.to_bits(), second.to_bits()), (0xc148, 0x3f80));

        assert_eq!(format!("{:?}", minus_twelve_and_a_half), "-12.5");
    }
}

fn main() {
    // GCC has a bfloat16 type on these targets, so the tests must not be configured out there.
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    assert!(cfg!(target_has_reliable_f16b));

    #[cfg(target_has_reliable_f16b)]
    bfloat16::run();
}
