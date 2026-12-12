//@ assembly-output: emit-asm
//@ only-x86_64-unknown-linux-gnu
//@ compile-flags: -Copt-level=2

// AVX is not part of the x86-64 baseline, so code that does not enable it has to run without it.

#![crate_type = "lib"]

use std::arch::x86_64::*;

// CHECK-LABEL: {{"?}}add{{"?}}:
// CHECK: {{[[:space:]]}}addsd
// CHECK: ret
#[unsafe(no_mangle)]
pub fn add(a: f64, b: f64) -> f64 {
    a + b
}

// CHECK-LABEL: {{"?}}less_than{{"?}}:
// CHECK: {{[[:space:]]}}cmpltpd
// CHECK: ret
#[unsafe(no_mangle)]
pub fn less_than(a: __m128d, b: __m128d) -> __m128d {
    unsafe { _mm_cmplt_pd(a, b) }
}
