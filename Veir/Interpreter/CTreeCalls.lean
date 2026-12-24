module

public import Veir.Interpreter.CTreeInterpreter
public import Veir.Interpreter.Calls

public section

open CTree

/-!
# Modules with external functions in the CTree-based interpreter

`CTree.resolveCalls` interprets a whole program, in which a call of a symbol that is not a function
is undefined behavior. `CTree.interpretModuleCall` interprets a function of a module that also calls
external functions: calls between the functions of the module are run, and a call of any other symbol
stays a `CallE` effect, to be given a meaning by whoever knows the external functions.
-/

namespace Veir
namespace CTree

/--
Trees with two kinds of call effects: calls of the functions of a module (left), and calls that stay
effects of the module (right).
-/
abbrev ModuleTree (α : Type) :=
  _root_.CTree.CTree (CallE ⊕ₑ (CallE ⊕ₑ (ErrorE ⊕ₑ UBE))) FreezeC α

/-- Take the calls of `tree` as calls of the functions of a module. -/
def toModuleTree {α : Type} (tree : FunctionTree α) : ModuleTree α :=
  _root_.CTree.interp (fun
    | .inl call => _root_.CTree.CTree.vis (.inl call) fun x => pure x
    | .inr e => _root_.CTree.CTree.vis (.inr (.inr e)) fun x => pure x) tree

/-- One call in the module `M`: the body of the callee if it is a function of `M`, and otherwise a
call effect of the module. -/
def moduleCallBody {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (call : CallEIn) :
    ModuleTree (CallE call) :=
  match M.functions[call.callee]? with
  | some f =>
    interpretFunction
      (fun opType properties resultTypes operands blockOperands mem regions => toModuleTree <|
        interpretOp' opType properties resultTypes operands blockOperands mem regions)
      f.1 call.arguments call.memory (ctx := ctx) f.2.1
  | none => _root_.CTree.CTree.vis (.inr (.inl call)) fun x => pure x

/-- Call `symbol` in the module `M`. The remaining call effects are the calls of symbols that are not
functions of `M`. -/
def interpretModuleCall {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (symbol : ByteArray)
    (args : Array RuntimeValue) (mem : MemoryState) :
    FunctionTree (MemoryState × Array RuntimeValue) :=
  _root_.CTree.mrec (moduleCallBody M) ⟨symbol, args, mem⟩

end CTree
end Veir
