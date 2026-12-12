// Compiler:
//
// Run-time:
//   status: 0

#![feature(
    cfg_target_has_reliable_f16_f128,
    core_intrinsics,
    f128,
    f16,
    link_llvm_intrinsics,
    portable_simd
)]
#![allow(internal_features)]

use std::fmt::Debug;
use std::hint::black_box;
use std::intrinsics::simd::{
    simd_add, simd_as, simd_cast, simd_div, simd_eq, simd_fabs, simd_fma, simd_fsqrt, simd_lt,
    simd_maximum_number_nsz, simd_minimum_number_nsz, simd_mul, simd_neg, simd_reduce_add_ordered,
    simd_reduce_add_unordered, simd_reduce_mul_ordered, simd_reduce_mul_unordered, simd_rem,
    simd_sub,
};
use std::intrinsics::{
    copysign, fabs, fadd_fast, fdiv_fast, fma, fmul_fast, fsub_fast, powi, sqrt,
};
use std::simd::{Simd, SimdElement};

unsafe extern "llvm-intrinsic" {
    #[link_name = "llvm.fma.f16"]
    fn llvm_fma_f16(a: f16, b: f16, c: f16) -> f16;
}

#[inline(never)]
extern "C" fn f16_extern_add(a: f16, b: f16) -> f16 {
    a + b
}

#[track_caller]
fn assert_f16(actual: f16, expected: f16) {
    assert_eq!(actual.to_bits(), expected.to_bits());
}

#[track_caller]
fn assert_simd_f16(actual: Simd<f16, 4>, expected: [f16; 4]) {
    assert_eq!(actual.to_array().map(f16::to_bits), expected.map(f16::to_bits));
}

#[track_caller]
fn assert_simd<T: SimdElement + PartialEq + Debug>(actual: Simd<T, 4>, expected: [T; 4]) {
    assert_eq!(actual.to_array(), expected);
}

fn simd<T: SimdElement>(arr: [T; 4]) -> Simd<T, 4> {
    black_box(Simd::from_array(arr))
}

fn test_scalar_conversions() {
    let one_and_half = black_box(1.5f16);
    assert_eq!(one_and_half as f32, 1.5f32);
    assert_eq!(one_and_half as f64, 1.5f64);

    let three_and_three_quarters = black_box(3.75f16);
    assert_eq!(three_and_three_quarters as u16, 3);
    assert_eq!(three_and_three_quarters as u128, 3);

    let neg = black_box(-2.5f16);
    assert_eq!(neg as i32, -2);
    assert_eq!(neg as u32, 0);
    assert_eq!(neg as i128, -2);

    assert_eq!(black_box(f16::NAN) as i32, 0);
    assert_eq!(black_box(f16::INFINITY) as i16, i16::MAX);
    assert_eq!(black_box(f16::NEG_INFINITY) as i16, i16::MIN);

    assert_f16(black_box(-2.0f32) as f16, -2.0);
    // `1 + 2^-11 + 2^-25` rounds to `0x3c01` directly, whereas `f64 -> f32 -> f16` double-rounds
    // to `0x3c00`.
    assert_f16(black_box(f64::from_bits(0x3ff0_0200_0800_0000)) as f16, f16::from_bits(0x3c01));
    assert_f16(black_box(1u16) as f16, 1.0);
    assert_f16(black_box(-42i32) as f16, -42.0);
    assert_f16(black_box(65519u32) as f16, f16::MAX);
    assert_f16(black_box(65520u32) as f16, f16::INFINITY);
    assert_f16(black_box(-42i128) as f16, -42.0);
    assert_f16(black_box(u128::MAX) as f16, f16::INFINITY);

    #[cfg(target_has_reliable_f128)]
    {
        assert_eq!(one_and_half as f128, 1.5f128);
        assert_f16(black_box(1.5f128) as f16, 1.5);
    }
}

fn test_scalar_ops_and_intrinsics() {
    let one = black_box(1.0f16);
    let two = black_box(2.0f16);
    let three = black_box(3.0f16);
    let fn_ptr: extern "C" fn(f16, f16) -> f16 = black_box(f16_extern_add);
    assert_f16(fn_ptr(one, two), 3.0);

    assert_f16(three - one, 2.0);
    assert_f16(two * three, 6.0);
    assert_f16(two / one, 2.0);
    assert_f16(black_box(7.0f16) % black_box(4.0f16), 3.0);
    assert_f16(-black_box(0.0f16), -0.0);

    assert_f16(unsafe { fadd_fast(one, two) }, 3.0);
    assert_f16(unsafe { fsub_fast(two, one) }, 1.0);
    assert_f16(unsafe { fmul_fast(two, three) }, 6.0);
    assert_f16(unsafe { fdiv_fast(three, two) }, 1.5);

    assert_f16(black_box(123.0f16).algebraic_add(black_box(456.0f16)), 579.0);
    assert_f16(black_box(456.0f16).algebraic_sub(black_box(123.0f16)), 333.0);
    assert_f16(two.algebraic_mul(three), 6.0);
    assert_f16(three.algebraic_div(two), 1.5);
    assert_f16(black_box(123.0f16).algebraic_rem(black_box(17.0f16)), 4.0);

    // `(1.5, 0x3c01, 0x8001)` evaluates to `0x3e01` when correctly rounded, whereas an `f32`
    // intermediate FMA double-rounds to `0x3e02`.
    let a = black_box(1.5f16);
    let b = black_box(f16::from_bits(0x3c01));
    let c = black_box(f16::from_bits(0x8001));
    let fma_expected = f16::from_bits(0x3e01);
    assert_f16(fma(a, b, c), fma_expected);
    assert_f16(unsafe { llvm_fma_f16(a, b, c) }, fma_expected);

    assert_f16(powi(two, 3), 8.0);
    assert_f16(sqrt(black_box(4.0f16)), 2.0);

    assert!(-three < one);
    assert!(black_box(-0.0f16) == black_box(0.0f16));
    assert!(!(black_box(f16::NAN) == black_box(f16::NAN)));
    assert!(black_box(f16::NAN) != one);
    assert!(!(black_box(f16::NAN) < one));

    const S_NAN: f16 = f16::from_bits(0x7c2a);
    const NEG_S_NAN: f16 = f16::from_bits(0xfc2a);
    assert_eq!((-black_box(S_NAN)).to_bits(), 0xfc2a);
    assert_eq!(fabs(black_box(NEG_S_NAN)).to_bits(), 0x7c2a);
    assert_eq!(copysign(black_box(S_NAN), -one).to_bits(), 0xfc2a);
    assert_eq!(copysign(black_box(NEG_S_NAN), one).to_bits(), 0x7c2a);
}

fn test_simd_f16() {
    let a = simd([1.0f16, -2.0, 3.0, 4.0]);
    let b = simd([2.0f16, 4.0, -1.5, 2.0]);

    unsafe {
        assert_simd_f16(simd_add(a, b), [3.0, 2.0, 1.5, 6.0]);
        assert_simd_f16(simd_sub(a, b), [-1.0, -6.0, 4.5, 2.0]);
        assert_simd_f16(simd_mul(a, b), [2.0, -8.0, -4.5, 8.0]);
        assert_simd_f16(simd_div(a, b), [0.5, -0.5, -2.0, 2.0]);
        assert_simd_f16(
            simd_rem(simd([5.0, 7.0, -5.0, 4.0]), simd([2.0, 4.0, 2.0, 2.0])),
            [1.0, 3.0, -1.0, 0.0],
        );
        let neg: Simd<f16, 4> = simd_neg(simd([1.0, -2.0, 0.0, f16::from_bits(0x7c2a)]));
        assert_eq!(
            neg.to_array().map(f16::to_bits),
            [(-1.0f16).to_bits(), (2.0f16).to_bits(), (-0.0f16).to_bits(), 0xfc2a],
        );

        let c1 = simd([-1.0f16, 2.0, f16::NAN, 0.0]);
        let c2 = simd([1.0f16, 2.0, 1.0, -0.0]);
        assert_simd(simd_eq(c1, c2), [0i16, -1, 0, -1]);
        assert_simd(simd_lt(c1, c2), [-1i16, 0, 0, 0]);

        let as_f32: Simd<f32, 4> = simd_cast(a);
        assert_simd(as_f32, [1.0f32, -2.0, 3.0, 4.0]);
        assert_simd_f16(simd_cast(as_f32), [1.0, -2.0, 3.0, 4.0]);
        assert_simd_f16(simd_cast(simd([1i32, -2, 3, 4])), [1.0, -2.0, 3.0, 4.0]);
        assert_simd_f16(simd_cast(simd([1u32, 2, 3, 4])), [1.0, 2.0, 3.0, 4.0]);
        assert_simd(simd_cast(a), [1i32, -2, 3, 4]);
        assert_simd(simd_cast(simd([1.0f16, 2.0, 3.0, 4.0])), [1u32, 2, 3, 4]);
        assert_simd(
            simd_as(simd([f16::NAN, f16::INFINITY, f16::NEG_INFINITY, -3.5f16])),
            [0i32, i32::MAX, i32::MIN, -3],
        );

        let m1 = simd([-1.0f16, 2.0, f16::NAN, 5.0]);
        let m2 = simd([1.0f16, 2.0, 1.0, f16::NAN]);
        assert_simd_f16(simd_minimum_number_nsz(m1, m2), [-1.0, 2.0, 1.0, 5.0]);
        assert_simd_f16(simd_maximum_number_nsz(m1, m2), [1.0, 2.0, 1.0, 5.0]);

        assert_f16(simd_reduce_add_ordered(a, black_box(0.5f16)), 6.5);
        assert_f16(simd_reduce_mul_ordered(a, black_box(2.0f16)), -48.0);
        assert_f16(simd_reduce_add_unordered(a), 6.0);
        // Per-op f16 rounding yields 0x3c28; reducing in f32 and truncating once yields 0x3c29.
        assert_f16(
            simd_reduce_mul_unordered(simd([f16::from_bits(0x3c0a); 4])),
            f16::from_bits(0x3c28),
        );

        let abs: Simd<f16, 4> = simd_fabs(simd([-3.0, 0.0, -0.0, f16::from_bits(0xfc2a)]));
        assert_eq!(
            abs.to_array().map(f16::to_bits),
            [(3.0f16).to_bits(), (0.0f16).to_bits(), (0.0f16).to_bits(), 0x7c2a],
        );
        assert_simd_f16(simd_fsqrt(simd([1.0, 4.0, 9.0, 16.0])), [1.0, 2.0, 3.0, 4.0]);
        assert_simd_f16(
            simd_fma(
                simd([1.5, -2.0, 3.0, 4.0]),
                simd([f16::from_bits(0x3c01), 4.0, -1.5, 2.0]),
                simd([f16::from_bits(0x8001), 1.0, 1.0, 1.0]),
            ),
            [f16::from_bits(0x3e01), -7.0, -3.5, 9.0],
        );
    }
}

fn main() {
    test_scalar_conversions();
    test_scalar_ops_and_intrinsics();
    test_simd_f16();
}
