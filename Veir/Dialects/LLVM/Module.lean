module

public import Veir.Interpreter.Calls
public import Veir.Dialects.LLVM.OpInfo
import all Veir.Interpreter.Memory

/-!
# The memory of a module

`MemoryState.ofModule M heapLimit` is the memory in which the functions of `M` start: as in
`veir-interpret`, a function has an object of no bytes, and a global variable an object with its
initial bytes.

The table of symbols never changes, and objects keep their bases, so in every memory that a run
reaches (`MemoryState.SymbolsAgree`), `llvm.mlir.addressof @s` returns the start of the object of `s`
(`interpretOp_addressof`), and `MemoryState.globalAt?` maps this pointer back to `s`.
-/

public section

namespace Veir

/-- Add an object of `size` bytes for the symbol `s` at the next base. -/
@[expose]
def MemoryState.addSymbol (mem : MemoryState) (s : ByteArray) (size : Nat) : MemoryState :=
  { mem with
    objects := mem.objects.push { base := mem.nextBase.toUInt64, size }
    globals := mem.globals.insert s mem.objects.size }

/-- Write the bytes `init`, not poison, from `base`. -/
@[expose]
def MemoryState.fillBytes (mem : MemoryState) (base : UInt64) (init : ByteArray) : MemoryState :=
  let bytes := (List.range init.size).foldl
    (fun bs i => bs.insert (base + i.toUInt64) (⟨init[i]!, 0⟩ : MemoryByte)) mem.bytes
  { mem with bytes }

/-- The memory of a module: an object of no bytes for each function, and an object for each global
variable, filled with its initial bytes. -/
@[expose]
def MemoryState.ofModule {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (heapLimit : Nat) :
    MemoryState :=
  let mem : MemoryState := { MemoryState.empty with heapLimit }
  let mem := M.functions.keys.foldl (fun mem s => mem.addSymbol s 0) mem
  M.globals.foldl (fun mem g =>
    (mem.addSymbol g.1 g.2.size).fillBytes mem.nextBase.toUInt64 g.2) mem

/-! ## Memories with the same symbols -/

/-- Every symbol of the memory names an object. -/
@[expose]
def MemoryState.SymbolsRecorded (mem : MemoryState) : Prop :=
  ∀ (s : ByteArray) (i : Nat), mem.globals[s]? = some i → ∃ o : MemoryObject, mem.objects[i]? = some o

/-- No two symbols of the memory have objects at the same address. -/
@[expose]
def MemoryState.SymbolBasesDistinct (mem : MemoryState) : Prop :=
  ∀ (s s' : ByteArray) (i i' : Nat) (o o' : MemoryObject),
    mem.globals[s]? = some i → mem.globals[s']? = some i' →
    mem.objects[i]? = some o → mem.objects[i']? = some o' → o.base = o'.base → s = s'

/-- `mem` has the symbols of `mem₀`, and every object of `mem₀` is still there with its base. -/
@[expose]
def MemoryState.SymbolsAgree (mem₀ mem : MemoryState) : Prop :=
  mem.globals = mem₀.globals ∧
    ∀ (i : Nat) (o : MemoryObject), mem₀.objects[i]? = some o →
      ∃ o' : MemoryObject, mem.objects[i]? = some o' ∧ o'.base = o.base

theorem MemoryState.SymbolsAgree.refl (mem : MemoryState) : mem.SymbolsAgree mem :=
  ⟨rfl, fun _ o h => ⟨o, h, rfl⟩⟩

theorem MemoryState.SymbolsAgree.trans {m₁ m₂ m₃ : MemoryState} (h₁ : m₁.SymbolsAgree m₂)
    (h₂ : m₂.SymbolsAgree m₃) : m₁.SymbolsAgree m₃ := by
  refine ⟨h₂.1.trans h₁.1, fun i o h => ?_⟩
  obtain ⟨o', h', hb⟩ := h₁.2 i o h
  obtain ⟨o'', h'', hb'⟩ := h₂.2 i o' h'
  exact ⟨o'', h'', hb'.trans hb⟩

/-- Distinct bases of the symbols carry over to a memory with the same symbols. -/
theorem MemoryState.SymbolsAgree.symbolBasesDistinct {mem₀ mem : MemoryState}
    (hrec : mem₀.SymbolsRecorded) (h : mem₀.SymbolsAgree mem) (hd : mem₀.SymbolBasesDistinct) :
    mem.SymbolBasesDistinct := by
  intro s s' i i' o o' hs hs' ho ho' hb
  rw [h.1] at hs hs'
  obtain ⟨p, hp⟩ := hrec s i hs
  obtain ⟨p', hp'⟩ := hrec s' i' hs'
  obtain ⟨q, hq, hqb⟩ := h.2 i p hp
  obtain ⟨q', hq', hqb'⟩ := h.2 i' p' hp'
  exact hd s s' i i' p p' hs hs' hp hp' (by grind)

/-! ## The symbols of a module -/

theorem MemoryState.symbolsRecorded_addSymbol {mem : MemoryState} (h : mem.SymbolsRecorded)
    (s : ByteArray) (size : Nat) : (mem.addSymbol s size).SymbolsRecorded := by
  intro s' i hi
  simp only [addSymbol, Std.HashMap.getElem?_insert] at hi ⊢
  split at hi
  · cases hi
    exact ⟨{ base := mem.nextBase.toUInt64, size }, by simp⟩
  · obtain ⟨o, ho⟩ := h s' i hi
    exact ⟨o, by grind⟩

theorem MemoryState.symbolsRecorded_ofModule {ctx : WfIRContext OpCode} (M : ModuleEnv ctx)
    (l : Nat) : (MemoryState.ofModule M l).SymbolsRecorded := by
  simp only [ofModule]
  refine List.foldlRecOn (motive := SymbolsRecorded) _ _ ?_
    fun mem h g _ => symbolsRecorded_addSymbol h g.1 g.2.size
  refine List.foldlRecOn (motive := SymbolsRecorded) _ _ ?_
    fun mem h s _ => symbolsRecorded_addSymbol h s 0
  intro s i hi
  simp [MemoryState.empty] at hi

private theorem MemoryState.mem_globals_foldl_functions {s : ByteArray} (keys : List ByteArray)
    (mem : MemoryState) (h : s ∈ keys ∨ s ∈ mem.globals) :
    s ∈ (keys.foldl (fun mem s => mem.addSymbol s 0) mem).globals := by
  induction keys generalizing mem with
  | nil => simpa using h
  | cons k keys ih =>
    refine ih _ ?_
    simp only [addSymbol, Std.HashMap.mem_insert, beq_iff_eq]
    grind

/-- Every function of a module has an object in the memory of the module. -/
theorem MemoryState.contains_ofModule {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (l : Nat)
    {s : ByteArray} (hs : s ∈ M.functions) : s ∈ (MemoryState.ofModule M l).globals := by
  simp only [ofModule]
  refine List.foldlRecOn (motive := fun mem : MemoryState => s ∈ mem.globals) _ _
    (mem_globals_foldl_functions _ _ (.inl (Std.HashMap.mem_keys.mpr hs))) fun mem h g _ => ?_
  simp [addSymbol, fillBytes, h]

/-! ## The address of a symbol -/

theorem MemoryState.pointerToGlobal_eq_some {mem : MemoryState} {s : ByteArray} {i : Nat}
    {o : MemoryObject} (hs : mem.globals[s]? = some i) (ho : mem.objects[i]? = some o) :
    mem.pointerToGlobal s = some ⟨o.base⟩ := by
  simp [pointerToGlobal, hs, ho]

theorem MemoryState.globalAt?_eq_some {mem : MemoryState} {s : ByteArray} {i : Nat}
    {o : MemoryObject} (hd : mem.SymbolBasesDistinct) (hs : mem.globals[s]? = some i)
    (ho : mem.objects[i]? = some o) : mem.globalAt? ⟨o.base⟩ = some s := by
  unfold globalAt?
  have hmem : s ∈ mem.globals.keys :=
    Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hs]))
  cases hf : mem.globals.keys.find? (mem.pointerToGlobal · = some ⟨o.base⟩) with
  | none =>
    have := List.find?_eq_none.mp hf s hmem
    simp [pointerToGlobal_eq_some hs ho] at this
  | some s' =>
    have hp := List.find?_some hf
    simp only [pointerToGlobal, decide_eq_true_eq, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Data.Pointer.mk.injEq] at hp
    obtain ⟨i', hs', o', ho', hb⟩ := hp
    exact congrArg some (hd s s' i i' o o' hs hs' ho ho' hb.symm).symm

/--
In a memory with the symbols of `mem₀`, `llvm.mlir.addressof` of a symbol `s` of `mem₀` returns the
start of the object of `s`. If no two symbols of `mem₀` have objects at the same address,
`MemoryState.globalAt?` maps this pointer back to `s`.
-/
theorem interpretOp_addressof {mem₀ mem : MemoryState} (hrec : mem₀.SymbolsRecorded)
    (hagree : mem₀.SymbolsAgree mem) {s : ByteArray} (hs : s ∈ mem₀.globals)
    (properties : propertiesOf (Llvm.mlir__addressof))
    (hname : properties.global_name.getName? = some s)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (layout : DataLayout) :
    ∃ p : Data.Pointer,
      Llvm.interpretOp' .mlir__addressof properties resultTypes operands blockOperands mem layout =
        .ok (#[.addr (.val p)], mem, none) ∧
      (∃ o, mem₀.objects[mem₀.globals[s]]? = some o ∧ p.address = o.base) ∧
      (mem₀.SymbolBasesDistinct → mem.globalAt? p = some s) := by
  have hi : mem₀.globals[s]? = some mem₀.globals[s] := Std.HashMap.getElem?_eq_some_getElem hs
  generalize mem₀.globals[s] = i at hi ⊢
  obtain ⟨o, ho⟩ := hrec s i hi
  obtain ⟨o', ho', hb⟩ := hagree.2 i o ho
  have hi' : mem.globals[s]? = some i := by rw [hagree.1]; exact hi
  refine ⟨⟨o'.base⟩, ?_, ⟨o, ho, hb⟩, fun hd => ?_⟩
  · have hp : mem.pointerToGlobalRef properties.global_name = some ⟨o'.base⟩ := by
      simp [MemoryState.pointerToGlobalRef, hname, MemoryState.pointerToGlobal_eq_some hi' ho']
    simp only [Llvm.interpretOp', hp]; rfl
  · exact MemoryState.globalAt?_eq_some (hagree.symbolBasesDistinct hrec hd) hi' ho'

/-- `interpretOp_addressof` for a function `s` of the module `M`, in a memory that a run from the
memory of `M` reaches. -/
theorem interpretOp_addressof_ofModule {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (l : Nat)
    {mem : MemoryState} (hagree : (MemoryState.ofModule M l).SymbolsAgree mem)
    (hd : (MemoryState.ofModule M l).SymbolBasesDistinct)
    {s : ByteArray} (hs : s ∈ M.functions)
    (properties : propertiesOf (Llvm.mlir__addressof))
    (hname : properties.global_name.getName? = some s)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (layout : DataLayout) :
    ∃ p : Data.Pointer,
      Llvm.interpretOp' .mlir__addressof properties resultTypes operands blockOperands mem layout =
        .ok (#[.addr (.val p)], mem, none) ∧ mem.globalAt? p = some s := by
  obtain ⟨p, h₁, -, h₃⟩ := interpretOp_addressof (MemoryState.symbolsRecorded_ofModule M l) hagree
    (MemoryState.contains_ofModule M l hs) properties hname resultTypes operands blockOperands layout
  exact ⟨p, h₁, h₃ hd⟩

end Veir
