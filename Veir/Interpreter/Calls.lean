module

public import Veir.Interpreter.Basic
import all Veir.Interpreter.Basic
import all Veir.Dialects.LLVM.OpInfo
import all Init.Internal.Order.Basic

/-!
# Calls between the functions of a module

`interpretFunction` interprets the calls of a function body with a `CallOracle`. This file ties the
knot: `interpretSym M` is the oracle that runs the functions of the module `M`, whose calls are
interpreted by `interpretSym M` itself.

`interpretSym` is a `partial_fixpoint`, so a run that never returns is undefined behavior. It exists
because the interpretation is monotone in the oracle, which the lemmas `*_rel` prove, from
`interpretCallWith_rel` for one call to `interpretFunction_rel` for a function.
-/

public section
namespace Veir
open Lean.Order

variable {ctx : WfIRContext OpCode}

/-! ## Monotonicity in the oracle -/

private theorem Interp.bind_rel {α β : Type} {x y : Interp α} {f g : α → Interp β} (hx : x ⊑ y)
    (hf : ∀ a, f a ⊑ g a) : (x >>= f) ⊑ (y >>= g) :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hf)

theorem interpretCallWith_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m)
    {P : Type} (callOpInterface : CallOpInterface P) (properties : P) (op : OperationPtr)
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) :
    interpretCallWith g₁ callOpInterface properties op state h ⊑
      interpretCallWith g₂ callOpInterface properties op state h := by
  unfold interpretCallWith
  split
  · refine Interp.bind_rel PartialOrder.rel_refl fun _ => ?_
    exact Interp.bind_rel (hg _ _ _) fun _ => PartialOrder.rel_refl
  · exact PartialOrder.rel_refl

theorem interpretOpWith_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m)
    (op : OperationPtr) (state : InterpreterState ctx) (h : op.InBounds ctx.raw) :
    interpretOpWith (some g₁) op state h ⊑ interpretOpWith (some g₂) op state h := by
  simp only [interpretOpWith]
  split
  · exact interpretCallWith_rel hg _ _ _ _ _
  · exact PartialOrder.rel_refl

theorem interpretOpChain_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m)
    (op : OperationPtr) (state : InterpreterState ctx) (h : op.InBounds ctx.raw) :
    interpretOpChain op state h (some g₁) ⊑ interpretOpChain op state h (some g₂) := by
  generalize hn : op.idxInParentFromTail ctx.raw = n
  induction n using Nat.strongRecOn generalizing op state with
  | ind n ih =>
    rw [interpretOpChain.eq_1, interpretOpChain.eq_1]
    apply Interp.bind_rel (interpretOpWith_rel hg op state h)
    rintro ⟨state', action⟩
    cases action with
    | some a => exact PartialOrder.rel_refl
    | none =>
      dsimp only
      split
      · exact PartialOrder.rel_refl
      · exact ih _ (by grind) _ state' _ rfl

theorem interpretBlock_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m)
    (b : BlockPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
    (h : b.InBounds ctx.raw) :
    interpretBlock b values state h (some g₁) ⊑ interpretBlock b values state h (some g₂) := by
  unfold interpretBlock
  apply Interp.bind_rel PartialOrder.rel_refl
  intro vars
  dsimp only
  split
  · exact PartialOrder.rel_refl
  · exact interpretOpChain_rel hg _ _ _

theorem interpretBlockCFG_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m) :
    ∀ (b : BlockPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
      (h : b.InBounds ctx.raw),
      interpretBlockCFG b values state h (some g₁) ⊑
        interpretBlockCFG b values state h (some g₂) := by
  refine interpretBlockCFG.fixpoint_induct (some g₁)
    (fun f => ∀ b values state h, f b values state h ⊑ interpretBlockCFG b values state h (some g₂))
    ?_ ?_
  · refine admissible_pi_apply (β := fun b => Array RuntimeValue → InterpreterState ctx →
        b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun b fb => ∀ values state h, fb values state h ⊑ interpretBlockCFG b values state h (some g₂))
      fun b => ?_
    refine admissible_pi_apply (β := fun _ => InterpreterState ctx →
        b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun values fv => ∀ state h, fv state h ⊑ interpretBlockCFG b values state h (some g₂))
      fun values => ?_
    refine admissible_pi_apply (β := fun _ =>
        b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun state fs => ∀ h, fs h ⊑ interpretBlockCFG b values state h (some g₂))
      fun state => ?_
    refine admissible_pi_apply (β := fun _ => Interp (InterpreterState ctx × Array RuntimeValue))
      (fun h fh => fh ⊑ interpretBlockCFG b values state h (some g₂))
      fun h => ?_
    exact Interp.admissible_of_ub _ (Interp.rel_iff.mpr (.inl rfl))
  · intro f hf b values state h
    rw [interpretBlockCFG.eq_1 (call := some g₂)]
    dsimp only
    rcases Interp.rel_iff.mp (interpretBlock_rel hg b values state h) with heq | heq
    · rw [heq]; exact Interp.rel_iff.mpr (.inl rfl)
    · rw [← heq]
      split
      · exact PartialOrder.rel_refl
      · split
        · exact hf _ _ _ _
        · exact PartialOrder.rel_refl
      · exact PartialOrder.rel_refl
      · exact PartialOrder.rel_refl

theorem interpretRegion_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m)
    (r : RegionPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
    (h : r.InBounds ctx.raw) :
    interpretRegion r values state h (some g₁) ⊑ interpretRegion r values state h (some g₂) := by
  unfold interpretRegion
  split
  · exact PartialOrder.rel_refl
  · exact interpretBlockCFG_rel hg _ _ _ _

theorem interpretFunction_rel {g₁ g₂ : CallOracle} (hg : ∀ s a m, g₁ s a m ⊑ g₂ s a m)
    {op : OperationPtr} (f : FunctionOp ctx.raw op) (values : Array RuntimeValue)
    (mem : MemoryState) (h : op.InBounds ctx.raw) :
    interpretFunction f values mem h (some g₁) ⊑ interpretFunction f values mem h (some g₂) := by
  unfold interpretFunction
  split
  · exact PartialOrder.rel_refl
  · exact Interp.bind_rel (interpretRegion_rel hg _ _ _ _) fun _ => PartialOrder.rel_refl

/-! ## The oracle of a module -/

/-- The symbols of a module: its functions, its interpreted external functions, and its global
variables, each by its decoded name. -/
structure ModuleEnv (ctx : WfIRContext OpCode) where
  functions : Std.HashMap ByteArray
    {op : OperationPtr // op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome}
  externals : ByteArray → Option (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue))
  /-- The global variables with their initial bytes. -/
  globals : List (ByteArray × ByteArray) := []

/-- The `FunctionOp` view of a function of a module. -/
@[expose]
def ModuleEnv.funcOp
    (f : {op : OperationPtr // op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome}) :
    FunctionOp ctx.raw f.1 :=
  (FunctionOp.of? f.1 ctx.raw).get f.2.2

/--
Call `symbol` in the module `M`: run the body of the function of that name, whose calls are
interpreted by `interpretSym M` again, or the external function of that name. Calling an unknown
symbol is undefined behavior, as in `CTree.resolveCalls`.
-/
def interpretSym (M : ModuleEnv ctx) (symbol : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match M.functions[symbol]?, M.externals symbol with
  | some f, _ => interpretFunction (ModuleEnv.funcOp f) args mem f.2.1 (some (interpretSym M))
  | none, some g => g args mem
  | none, none => .ub none
partial_fixpoint monotonicity by
  intro x y hxy symbol args mem
  dsimp only
  split
  · exact interpretFunction_rel (fun s a m => hxy s a m) _ _ _ _
  · exact PartialOrder.rel_refl
  · exact PartialOrder.rel_refl

theorem interpretSym_eq_function (M : ModuleEnv ctx) {s : ByteArray} {f}
    (hf : M.functions[s]? = some f) (args : Array RuntimeValue) (mem : MemoryState) :
    interpretSym M s args mem =
      interpretFunction (ModuleEnv.funcOp f) args mem f.2.1 (some (interpretSym M)) := by
  rw [interpretSym.eq_1]; simp only [hf]

theorem interpretSym_eq_external (M : ModuleEnv ctx) {s : ByteArray} {g}
    (hf : M.functions[s]? = none) (hg : M.externals s = some g)
    (args : Array RuntimeValue) (mem : MemoryState) :
    interpretSym M s args mem = g args mem := by
  rw [interpretSym.eq_1]; simp only [hf, hg]

theorem interpretSym_eq_ub (M : ModuleEnv ctx) {s : ByteArray}
    (hf : M.functions[s]? = none) (hg : M.externals s = none)
    (args : Array RuntimeValue) (mem : MemoryState) :
    interpretSym M s args mem = .ub none := by
  rw [interpretSym.eq_1]; simp only [hf, hg]

/-! ## Resolving callees -/

section resolveCallee

variable {P : Type} {callOpInterface : CallOpInterface P} {properties : P}
  {operands : Array RuntimeValue} {mem : MemoryState}

/-- A call of the symbol `ref` calls its decoded name. -/
theorem resolveCallee_symbol {ref : FlatSymbolRefAttr} {s : ByteArray}
    (hcallee : callOpInterface.getCallableForCallee? properties operands = some (.symbol ref))
    (hname : ref.getName? = some s) :
    resolveCallee callOpInterface properties operands mem =
      .ok (s, callOpInterface.getArgOperands properties operands) := by
  simp [resolveCallee, hcallee, hname]

/-- A call through the pointer to the start of the object of `s` calls `s`. -/
theorem resolveCallee_pointer {p : Data.Pointer} {s : ByteArray}
    (hcallee : callOpInterface.getCallableForCallee? properties operands =
      some (.value (.addr (.val p))))
    (hs : mem.globalAt? p = some s) :
    resolveCallee callOpInterface properties operands mem =
      .ok (s, callOpInterface.getArgOperands properties operands) := by
  simp [resolveCallee, hcallee, hs]

/-- A call through a poison pointer is undefined behavior. -/
theorem resolveCallee_poison
    (hcallee : callOpInterface.getCallableForCallee? properties operands =
      some (.value (.addr .poison))) :
    resolveCallee callOpInterface properties operands mem = .ub none := by
  simp [resolveCallee, hcallee]

/-- A call through a pointer that is not the start of the object of a symbol is undefined
behavior. -/
theorem resolveCallee_not_global {p : Data.Pointer}
    (hcallee : callOpInterface.getCallableForCallee? properties operands =
      some (.value (.addr (.val p))))
    (hs : mem.globalAt? p = none) :
    resolveCallee callOpInterface properties operands mem = .ub none := by
  simp [resolveCallee, hcallee, hs]

/-- A direct `llvm.call` without operand bundles calls the symbol it names on all its operands. -/
theorem resolveCallee_llvm_direct {properties : LLVMCallProperties} {ref : FlatSymbolRefAttr}
    {s : ByteArray} (hcallee : properties.callee = some ref) (hname : ref.getName? = some s)
    (hsegments : properties.extra.entries.find?
      (fun (k, _) => k == "operandSegmentSizes".toUTF8) = none) :
    resolveCallee Llvm.callInterface properties operands mem = .ok (s, operands) := by
  rw [resolveCallee_symbol (ref := ref) (by simp [Llvm.callInterface, hcallee]) hname]
  simp only [Llvm.callInterface, hcallee, hsegments]
  simp

/-- An indirect `llvm.call` without operand bundles calls the symbol its first operand points to on
the remaining operands. -/
theorem resolveCallee_llvm_indirect {properties : LLVMCallProperties} {p : Data.Pointer}
    {s : ByteArray} (hcallee : properties.callee = none)
    (hp : operands[0]? = some (.addr (.val p))) (hs : mem.globalAt? p = some s)
    (hsegments : properties.extra.entries.find?
      (fun (k, _) => k == "operandSegmentSizes".toUTF8) = none) :
    resolveCallee Llvm.callInterface properties operands mem = .ok (s, operands.extract 1) := by
  rw [resolveCallee_pointer (p := p) (by simp [Llvm.callInterface, hcallee, hp]) hs]
  simp only [Llvm.callInterface, hcallee, hsegments]
  simp

end resolveCallee

/-! ## Interpreting call operations -/

/-- With an oracle, an operation whose type has a call interface is interpreted as a call. -/
theorem interpretOpWith_call (c : CallOracle) {op : OperationPtr} (state : InterpreterState ctx)
    (h : op.InBounds ctx.raw) {opType : OpCode} {callOpInterface}
    (htype : op.getOpType! ctx.raw = opType)
    (hcall : HasOpInfo.callOpInterface? opType = some callOpInterface) :
    interpretOpWith (some c) op state h =
      interpretCallWith c callOpInterface (op.getProperties! ctx.raw opType) op state h := by
  subst htype
  simp only [interpretOpWith, hcall]

/-- A call whose callee resolves to `s` runs the oracle at `s`, and sets the results of the operation
to what the oracle returns. -/
theorem interpretCallWith_of_resolveCallee (c : CallOracle) {P : Type}
    {callOpInterface : CallOpInterface P} {properties : P} {op : OperationPtr}
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) {s : ByteArray}
    {operands args : Array RuntimeValue}
    (hops : state.variables.getOperandValues op = some operands)
    (hcallee : resolveCallee callOpInterface properties operands state.memory = .ok (s, args)) :
    interpretCallWith c callOpInterface properties op state h = (do
      let (mem, results) ← c s args state.memory
      let newVars ← Interp.withBlame op (state.variables.setResultValues? op results : Interp _)
      return (⟨newVars, mem⟩, none)) := by
  simp only [interpretCallWith, hops, hcallee, Interp.withBlame_ok, Interp.bind_ok]

/-- A call whose callee is undefined behavior to resolve is undefined behavior at the operation. -/
theorem interpretCallWith_of_resolveCallee_ub (c : CallOracle) {P : Type}
    {callOpInterface : CallOpInterface P} {properties : P} {op : OperationPtr}
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) {operands : Array RuntimeValue}
    (hops : state.variables.getOperandValues op = some operands)
    (hcallee : resolveCallee callOpInterface properties operands state.memory = .ub none) :
    interpretCallWith c callOpInterface properties op state h = .ub (some op) := by
  simp only [interpretCallWith, hops, hcallee]
  rfl

end Veir
