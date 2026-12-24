// RUN: CTREE
// RUN: LLUBI

// The return of a callee ends the lifetime of its own stack objects only: the
// object of `main` is still live after a call of a function with an `alloca`.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "scratch", function_type = !llvm.func<void ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %q = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    "llvm.store"(%one, %q) : (i64, !llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %seven = "llvm.mlir.constant"() <{value = 7 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    "llvm.store"(%seven, %p) : (i64, !llvm.ptr) -> ()
    "llvm.call"() <{callee = @scratch}> : () -> ()
    %x = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.return"(%x) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000007#64]
