import Veir.Interpreter.Basic
import Veir.Input
import UnitTest.Helpers

/-! # Tests of calls in the interpreter -/

open Veir
open Veir.Input

/--
`main` calls `fact`, which calls itself and the external function `mul`, `indirect` calls through its
argument, `dangling` returns the address of its stack object, and `unknown` calls a symbol that does
not exist.
-/
private def parsed := parseSourceString! r#""builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    %n = "llvm.mlir.constant"() <{value = 5 : i64}> : () -> i64
    %r = "llvm.call"(%n) <{callee = @fact}> : (i64) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "fact", function_type = !llvm.func<i64 (i64)>}> ({
  ^entry(%n : i64):
    %zero = "llvm.mlir.constant"() <{value = 0 : i64}> : () -> i64
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %is_zero = "llvm.icmp"(%n, %zero) <{predicate = 0 : i64}> : (i64, i64) -> i1
    "llvm.cond_br"(%is_zero)[^base, ^step] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^base:
    "llvm.return"(%one) : (i64) -> ()
  ^step:
    %m = "llvm.sub"(%n, %one) : (i64, i64) -> i64
    %f = "llvm.call"(%m) <{callee = @fact}> : (i64) -> i64
    %r = "llvm.call"(%n, %f) <{callee = @mul}> : (i64, i64) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "indirect", function_type = !llvm.func<i64 (ptr)>}> ({
  ^entry(%callee : !llvm.ptr):
    %r = "llvm.call"(%callee) : (!llvm.ptr) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "dangling", function_type = !llvm.func<ptr ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    "llvm.return"(%p) : (!llvm.ptr) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "load_dangling", function_type = !llvm.func<i64 ()>}> ({
    %p = "llvm.call"() <{callee = @dangling}> : () -> !llvm.ptr
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "unknown", function_type = !llvm.func<i64 ()>}> ({
    %r = "llvm.call"() <{callee = @missing}> : () -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
}) : () -> ()"#.toUTF8

private def ctx := parsed.1

private def i64 (n : Nat) : RuntimeValue := .int 64 (.val n)

/-- The outcome of an interpretation, without its memory. -/
private def outcome (result : Interp (MemoryState × Array RuntimeValue)) : String :=
  match result with
  | .ok (_, values) => s!"{values}"
  | .ub _ => "UB"
  | .fail _ => "fail"

/-! ## A function with an oracle for its calls -/

/-- Run `op` with `args`, and interpret its calls with `call`. -/
private def runFunction (op : OperationPtr) (args : Array RuntimeValue) (call : Option CallOracle)
    (mem : MemoryState := .empty) : String :=
  match FunctionOp.of? op ctx.raw with
  | some funcOp =>
    if h : op.InBounds ctx.raw then outcome (interpretFunction funcOp args mem h call)
    else "out of bounds"
  | none => "not a function"

private def main := parsed.2.body! ctx.raw
private def fact := main.next! ctx.raw
private def indirect := fact.next! ctx.raw

/-- An oracle that knows the function `f`, which returns its number of arguments. -/
private def countArguments (f : String) : CallOracle := fun callee args mem =>
  if callee == f.toUTF8 then .ok (mem, #[i64 args.size]) else .ub none

-- The oracle gives the meaning of a direct call.

#guard runFunction main #[] (some (countArguments "fact")) = s!"{#[i64 1]}"
#guard runFunction main #[] (some (countArguments "other")) = "UB"

-- Without an oracle, calls are not interpreted.

#guard runFunction main #[] none = "fail"

-- An indirect call runs the function whose object its first operand points to.

private def memWithF : MemoryState :=
  match MemoryState.empty.alloc 0 with
  | .ok (mem, _) => { mem with globals := mem.globals.insert "f".toUTF8 1 }
  | _ => .empty

#guard runFunction indirect #[.addr (.val ⟨0x10000⟩)] (some (countArguments "f")) memWithF =
  s!"{#[i64 0]}"
#guard runFunction indirect #[.addr (.val ⟨0x10001⟩)] (some (countArguments "f")) memWithF = "UB"
#guard runFunction indirect #[.addr .poison] (some (countArguments "f")) memWithF = "UB"
