// Compiler:
//
// Run-time:
//   status: 0

// The SSE and SSE2 comparisons take their predicate as an immediate, which GCC only has builtins
// for with AVX: without it, each predicate is a builtin of its own.

#![feature(link_llvm_intrinsics, simd_ffi)]
#![allow(internal_features)]

#[cfg(target_arch = "x86_64")]
mod comparisons {
    use std::arch::x86_64::*;
    use std::cmp::Ordering::{self, Equal, Less};
    use std::hint::black_box;
    use std::mem::transmute;

    /// Whether a predicate holds for an ordering, `None` being that of a pair with a NaN.
    type Holds = fn(Option<Ordering>) -> bool;
    type Single = unsafe fn(__m128, __m128) -> __m128;
    type Double = unsafe fn(__m128d, __m128d) -> __m128d;

    // The 8 predicates SSE/SSE2 support directly (immediates 0..8).
    const COMPARISONS: [(Holds, Single, Single, Double, Double); 8] = [
        (
            |ordering| ordering == Some(Equal),
            _mm_cmpeq_ps,
            _mm_cmpeq_ss,
            _mm_cmpeq_pd,
            _mm_cmpeq_sd,
        ),
        (|ordering| ordering == Some(Less), _mm_cmplt_ps, _mm_cmplt_ss, _mm_cmplt_pd, _mm_cmplt_sd),
        (
            |ordering| matches!(ordering, Some(Less | Equal)),
            _mm_cmple_ps,
            _mm_cmple_ss,
            _mm_cmple_pd,
            _mm_cmple_sd,
        ),
        (
            |ordering| ordering.is_none(),
            _mm_cmpunord_ps,
            _mm_cmpunord_ss,
            _mm_cmpunord_pd,
            _mm_cmpunord_sd,
        ),
        (
            |ordering| ordering != Some(Equal),
            _mm_cmpneq_ps,
            _mm_cmpneq_ss,
            _mm_cmpneq_pd,
            _mm_cmpneq_sd,
        ),
        (
            |ordering| ordering != Some(Less),
            _mm_cmpnlt_ps,
            _mm_cmpnlt_ss,
            _mm_cmpnlt_pd,
            _mm_cmpnlt_sd,
        ),
        (
            |ordering| !matches!(ordering, Some(Less | Equal)),
            _mm_cmpnle_ps,
            _mm_cmpnle_ss,
            _mm_cmpnle_pd,
            _mm_cmpnle_sd,
        ),
        (|ordering| ordering.is_some(), _mm_cmpord_ps, _mm_cmpord_ss, _mm_cmpord_pd, _mm_cmpord_sd),
    ];

    const VALUES: [f64; 6] = [-1.0, -0.0, 0.0, 1.0, f64::INFINITY, f64::NAN];

    fn single_bits(vector: __m128) -> [u32; 4] {
        unsafe { transmute(vector) }
    }

    fn double_bits(vector: __m128d) -> [u64; 2] {
        unsafe { transmute(vector) }
    }

    fn mask(holds: bool) -> u64 {
        if holds { !0 } else { 0 }
    }

    fn check(x: f64, y: f64) {
        let singles = unsafe {
            (
                _mm_setr_ps(x as f32, y as f32, 1.0, y as f32),
                _mm_setr_ps(y as f32, x as f32, 1.0, x as f32),
            )
        };
        let doubles = unsafe { (_mm_setr_pd(x, y), _mm_setr_pd(y, x)) };
        let [_, single1, single2, single3] = single_bits(singles.0);
        let [_, double1] = double_bits(doubles.0);

        for (index, &(holds, ps, ss, pd, sd)) in COMPARISONS.iter().enumerate() {
            let direct = mask(holds(x.partial_cmp(&y)));
            let swapped = mask(holds(y.partial_cmp(&x)));
            let same = mask(holds(Some(Equal)));
            let context = format_args!("predicate {index} on {x} and {y}");

            assert_eq!(
                single_bits(unsafe { ps(singles.0, singles.1) }),
                [direct as u32, swapped as u32, same as u32, swapped as u32],
                "packed single {context}",
            );
            // The scalar comparisons take the upper lanes from their first operand.
            assert_eq!(
                single_bits(unsafe { ss(singles.0, singles.1) }),
                [direct as u32, single1, single2, single3],
                "scalar single {context}",
            );
            assert_eq!(
                double_bits(unsafe { pd(doubles.0, doubles.1) }),
                [direct, swapped],
                "packed double {context}",
            );
            assert_eq!(
                double_bits(unsafe { sd(doubles.0, doubles.1) }),
                [direct, double1],
                "scalar double {context}",
            );
        }
    }

    // `_CMP_ORD_Q` (7) is the last SSE predicate and `_CMP_EQ_UQ` (8) is the first AVX-only one.
    #[target_feature(enable = "avx")]
    fn check_avx(x: f64, y: f64) {
        let ordering = x.partial_cmp(&y);
        let cases: [(u64, Single, Single, Double, Double); 2] = [
            (
                mask(ordering.is_some()),
                _mm_cmp_ps::<_CMP_ORD_Q>,
                _mm_cmp_ss::<_CMP_ORD_Q>,
                _mm_cmp_pd::<_CMP_ORD_Q>,
                _mm_cmp_sd::<_CMP_ORD_Q>,
            ),
            (
                mask(matches!(ordering, Some(Equal) | None)),
                _mm_cmp_ps::<_CMP_EQ_UQ>,
                _mm_cmp_ss::<_CMP_EQ_UQ>,
                _mm_cmp_pd::<_CMP_EQ_UQ>,
                _mm_cmp_sd::<_CMP_EQ_UQ>,
            ),
        ];

        let singles = (_mm_set1_ps(x as f32), _mm_set1_ps(y as f32));
        let doubles = (_mm_set1_pd(x), _mm_set1_pd(y));
        let [_, single1, single2, single3] = single_bits(singles.0);
        let [_, double1] = double_bits(doubles.0);

        for (expected, ps, ss, pd, sd) in cases {
            assert_eq!(single_bits(unsafe { ps(singles.0, singles.1) }), [expected as u32; 4]);
            assert_eq!(
                single_bits(unsafe { ss(singles.0, singles.1) }),
                [expected as u32, single1, single2, single3],
            );
            assert_eq!(double_bits(unsafe { pd(doubles.0, doubles.1) }), [expected; 2]);
            assert_eq!(double_bits(unsafe { sd(doubles.0, doubles.1) }), [expected, double1]);
        }
    }

    // Calling the same intrinsic instance with an AVX predicate first must not cache the AVX
    // builtin for a later non-AVX caller using an SSE predicate.
    extern "llvm-intrinsic" {
        #[link_name = "llvm.x86.sse2.cmp.pd"]
        fn shared_cmppd(a: __m128d, b: __m128d, imm8: i8) -> __m128d;
    }

    #[inline(never)]
    #[target_feature(enable = "avx")]
    fn shared_avx_call(a: __m128d, b: __m128d) -> __m128d {
        unsafe { shared_cmppd(a, b, _CMP_EQ_UQ as i8) }
    }

    #[inline(never)]
    fn shared_sse_call(a: __m128d, b: __m128d) -> __m128d {
        unsafe { shared_cmppd(a, b, _CMP_LT_OS as i8) }
    }

    pub fn run() {
        let a = black_box(unsafe { _mm_setr_pd(1.0, f64::NAN) });
        let b = black_box(unsafe { _mm_setr_pd(2.0, 2.0) });
        if is_x86_feature_detected!("avx") {
            assert_eq!(double_bits(unsafe { shared_avx_call(a, b) }), [0, !0]);
        }
        assert_eq!(double_bits(shared_sse_call(a, b)), [!0, 0]);

        for x in VALUES {
            for y in VALUES {
                let (x, y) = (black_box(x), black_box(y));
                check(x, y);
                if is_x86_feature_detected!("avx") {
                    unsafe { check_avx(x, y) };
                }
            }
        }
    }
}

fn main() {
    #[cfg(target_arch = "x86_64")]
    comparisons::run();
}
