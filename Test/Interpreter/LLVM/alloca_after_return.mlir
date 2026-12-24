// RUN: CTREE
// RUN: LLUBI

// The callee returns the address of its own stack object, which is dead once the
// callee has returned, so the load in `main` is undefined behaviour.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "dangling", function_type = !llvm.func<ptr ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    "llvm.store"(%one, %p) : (i64, !llvm.ptr) -> ()
    "llvm.return"(%p) : (!llvm.ptr) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    %p = "llvm.call"() <{callee = @dangling}> : () -> !llvm.ptr
    %x = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.return"(%x) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior
