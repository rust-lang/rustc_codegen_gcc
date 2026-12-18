// Compiler:
//
// Run-time:
//   status: 0

// `llvm.smax` compares its operands as signed integers whatever the type they are declared with.

#![feature(link_llvm_intrinsics, repr_simd, simd_ffi)]
#![allow(clashing_extern_declarations, internal_features, non_camel_case_types)]

use std::hint::black_box;
use std::mem::transmute;

#[derive(Clone, Copy)]
#[repr(simd)]
struct i32x4([i32; 4]);

#[derive(Clone, Copy)]
#[repr(simd)]
struct u32x4([u32; 4]);

extern "llvm-intrinsic" {
    #[link_name = "llvm.smax.v4i32"]
    fn signed_max(a: i32x4, b: i32x4) -> i32x4;
    #[link_name = "llvm.smax.v4i32"]
    fn unsigned_max(a: u32x4, b: u32x4) -> u32x4;
}

fn main() {
    let a = [i32::MIN, -1, 7, i32::MAX];
    let b = [0, -2, 7, -1];
    let expected = [0, -1, 7, i32::MAX];

    let maximum = unsafe { signed_max(black_box(i32x4(a)), black_box(i32x4(b))) };
    assert_eq!(unsafe { transmute::<i32x4, [i32; 4]>(maximum) }, expected);

    let (a, b) = (a.map(|lane| lane as u32), b.map(|lane| lane as u32));
    let maximum = unsafe { unsigned_max(black_box(u32x4(a)), black_box(u32x4(b))) };
    assert_eq!(unsafe { transmute::<u32x4, [u32; 4]>(maximum) }, expected.map(|lane| lane as u32));
}
