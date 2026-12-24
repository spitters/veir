import Veir.Interpreter.CTreeCalls
import Veir.Dialects.LLVM.Module
import Veir.Input
import UnitTest.Helpers

/-! # Tests of calls in the interpreter -/

open Veir
open Veir.Input

/--
`main` calls `fact`, which calls itself and the external function `mul`, `indirect` calls through its
argument, `dangling` returns the address of its stack object, `unknown` calls a symbol that does not
exist, `calls_unknown` calls `unknown`, and `by_address` and `load_global` take the addresses of a
function and of a global.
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
  "llvm.func"() <{sym_name = "calls_unknown", function_type = !llvm.func<i64 ()>}> ({
    %r = "llvm.call"() <{callee = @unknown}> : () -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "by_address", function_type = !llvm.func<i64 ()>}> ({
    %main = "llvm.mlir.addressof"() <{global_name = @main}> : () -> !llvm.ptr
    %r = "llvm.call"(%main) <{callee = @indirect}> : (!llvm.ptr) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "load_global", function_type = !llvm.func<i8 ()>}> ({
    %p = "llvm.mlir.addressof"() <{global_name = @greeting}> : () -> !llvm.ptr
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i8
    "llvm.return"(%r) : (i8) -> ()
  }) : () -> ()
  "llvm.mlir.global"() <{addr_space = 0 : i32, constant, global_type = !llvm.array<5 x i8>, linkage = #llvm.linkage<internal>, sym_name = "greeting", value = "hello"}> ({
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

/-! ## The functions of a module -/

/-- The operations from `op` to the end of its block. -/
private partial def opsFrom (op : OperationPtr) : List OperationPtr :=
  op :: ((op.getNextOp! ctx.raw).map opsFrom).getD []

/-- The functions of the module, with `mul` as an external function. -/
private def module : ModuleEnv ctx where
  functions := (opsFrom main).foldl (init := {}) fun functions op =>
    if h : op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome then
      functions.insert (ModuleEnv.funcOp ⟨op, h⟩).getSymName.value ⟨op, h⟩
    else functions
  externals name :=
    if name == "mul".toUTF8 then
      some fun args mem =>
        match args with
        | #[.int 64 (.val a), .int 64 (.val b)] => .ok (mem, #[.int 64 (.val (a * b))])
        | _ => .fail none
    else none

private def runSym (name : String) (args : Array RuntimeValue) : String :=
  outcome (interpretSym module name.toUTF8 args .empty)

-- Recursion, and calls of an external function.

#guard runSym "main" #[] = s!"{#[i64 120]}"
#guard runSym "mul" #[i64 6, i64 7] = s!"{#[i64 42]}"

-- A stack object is dead once its function has returned.

#guard runSym "load_dangling" #[] = "UB"

-- A call of a symbol that is neither a function nor an external function is undefined behavior.

#guard runSym "unknown" #[] = "UB"
#guard runSym "missing" #[] = "UB"

/-! ## The memory of a module -/

private def greeting : ByteArray := "hello".toUTF8

private def moduleMemory (heapLimit : Nat := 2 ^ 64) : MemoryState :=
  .ofModule { module with globals := [("greeting".toUTF8, greeting)] } heapLimit

private def runInModule (name : String) (heapLimit : Nat := 2 ^ 64) : String :=
  outcome (interpretSym module name.toUTF8 #[] (moduleMemory heapLimit))

-- The address of a function can be called, and the address of a global be loaded from.

#guard runInModule "by_address" = s!"{#[i64 120]}"
#guard runInModule "load_global" = s!"{#[RuntimeValue.int 8 (.val greeting[0]!.toBitVec)]}"

-- The pointer to each symbol leads back to the symbol.

#guard moduleMemory.globals.size = 10
#guard moduleMemory.globals.keys.all fun name =>
  ((moduleMemory.pointerToGlobal name).bind moduleMemory.globalAt?) == some name

-- An `alloca` past the heap limit is a failure, not undefined behavior.

#guard runInModule "dangling" ≠ "fail"
#guard runInModule "dangling" (heapLimit := moduleMemory.nextBase + 8) = "fail"

/-! ## The functions of a module in the CTree-based interpreter -/

/-- Run `tree` up to its first call effect, and return its callee, arguments and call depth. -/
private partial def firstCall {α : Type} (tree : FunctionTree α) : Option (String × String × Nat) :=
  match tree.unfold with
  | .tau (.inl .c1) next => firstCall (next PUnit.unit)
  | .tau (.inr choice) next => firstCall (next (0 : FreezeC choice))
  | .vis (.inl call) _ =>
    some (String.fromUTF8! call.callee, s!"{call.arguments}", call.memory.depth)
  | .vis (.inr _) _ | .ret _ => none

private def firstCallOf (name : String) (args : Array RuntimeValue) :
    Option (String × String × Nat) :=
  firstCall (CTree.interpretModuleCall module name.toUTF8 args moduleMemory)

-- A call of a function of the module is run, and a call of any other symbol is an effect.
-- TODO: Test whole runs once performance improves.

#guard firstCallOf "mul" #[i64 6, i64 7] = some ("mul", s!"{#[i64 6, i64 7]}", 0)
#guard firstCallOf "unknown" #[] = some ("missing", "#[]", 1)
#guard firstCallOf "calls_unknown" #[] = some ("missing", "#[]", 2)
