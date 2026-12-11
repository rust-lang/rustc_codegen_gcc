// Compiler:
//
// Run-time:
//   status: 0
//   stdout: 42

// With fat LTO, the LTO frontend compiles the final object file: it must get the GCC arguments
// passed with `-Cllvm-args` too (https://github.com/rust-lang/rustc_codegen_gcc/issues/1020).
// The CI compiles this file with `-Cllvm-args=-fcf-protection=full` and checks that
// `cg_gcc_bump`, which is called indirectly, starts with `endbr64`.

use std::hint::black_box;

static mut COUNTER: u64 = 0;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn cg_gcc_bump(value: u64) -> u64 {
    unsafe {
        COUNTER += value;
        COUNTER
    }
}

fn main() {
    let bump: extern "C" fn(u64) -> u64 = black_box(cg_gcc_bump);
    println!("{}", bump(41) + 1);
}
