module

public import Veir.Interpreter.Memory
import all Veir.Interpreter.Memory

/-!
# Allocation and lifetime of memory objects

* `MemoryState.alloc_spec` and `MemoryState.alloc_fail_iff` characterize allocation: the new object
  lies past every other object and below the heap limit.
* `MemoryState.popFrame_getElem?_of_eq` and `MemoryState.popFrame_getElem?_of_ne` characterize the
  return of a function: the objects of its frame are dead, and the others are unchanged.
* `MemoryState.llvmLoad_dead` and `MemoryState.llvmStore_dead`: an access of memory that no live
  object holds is undefined behavior.
-/

public section

namespace Veir

open Veir.Data

/-! ## The next base address -/

private theorem MemoryState.le_foldl_end (l : List MemoryObject) (init : Nat) :
    init ≤ l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) init ∧
    ∀ o ∈ l, o.base.toNat + o.size + 1 ≤
      l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) init := by
  induction l generalizing init with
  | nil => simp
  | cons o l ih => grind

/-- Every object ends, with its guard byte, at or before `nextBase`. -/
theorem MemoryState.end_le_nextBase (mem : MemoryState) {o : MemoryObject} (ho : o ∈ mem.objects) :
    o.base.toNat + o.size + 1 ≤ mem.nextBase := by
  have := (le_foldl_end mem.objects.toList arenaSize.toNat).2 o (Array.mem_toList_iff.mpr ho)
  simp only [nextBase, ← Array.foldl_toList, show objectAlignment.toNat = 16 from rfl]
  omega

theorem MemoryState.nextBase_mod (mem : MemoryState) : mem.nextBase % 16 = 0 :=
  Nat.mul_mod_left _ _

/-- The next object lies past the arena, so its address is not a small integer. -/
theorem MemoryState.arena_le_nextBase (mem : MemoryState) : arenaSize.toNat ≤ mem.nextBase := by
  have := (le_foldl_end mem.objects.toList arenaSize.toNat).1
  simp only [nextBase, ← Array.foldl_toList, show objectAlignment.toNat = 16 from rfl]
  omega

/-! ## Allocation -/

/-- A successful allocation appends an object at the next base, which is aligned to 16 bytes and
past every other object, with a guard byte in between. The rest of the memory is unchanged. -/
theorem MemoryState.alloc_spec {mem mem' : MemoryState} {n : UInt64} {frame : Option Nat}
    {p : Pointer} (h : mem.alloc n frame = .ok (mem', p)) :
    p.address.toNat % 16 = 0 ∧ p.address.toNat = mem.nextBase ∧
    mem'.objects = mem.objects.push { base := p.address, size := n.toNat, frame } ∧
    mem'.bytes = mem.bytes ∧ mem'.globals = mem.globals ∧ mem'.heapLimit = mem.heapLimit ∧
    mem'.depth = mem.depth ∧
    (∀ o ∈ mem.objects, o.base.toNat + o.size < p.address.toNat) ∧
    p.address.toNat + n.toNat < mem.heapLimit := by
  simp only [alloc] at h
  split at h
  · cases h
  · rename_i hlim
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb : mem.nextBase.toUInt64.toNat = mem.nextBase :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    have hmod := mem.nextBase_mod
    refine ⟨by simp only [hb, hmod], hb, rfl, rfl, rfl, rfl, rfl, fun o ho => ?_, ?_⟩
    · have := mem.end_le_nextBase ho
      simp only [hb]; omega
    · simp only [hb]; omega

theorem MemoryState.alloc_ne_ub (mem : MemoryState) (n : UInt64) (frame : Option Nat)
    (op : Option OperationPtr) : mem.alloc n frame ≠ .ub op := by
  simp only [alloc]; split <;> simp

/-- Allocation fails exactly when the object with its guard byte would end past the heap limit, for
a heap limit within the address space. -/
theorem MemoryState.alloc_fail_iff (mem : MemoryState) (n : UInt64) (frame : Option Nat)
    (hlim : mem.heapLimit ≤ 2 ^ 64) :
    (∃ op, mem.alloc n frame = .fail op) ↔ mem.nextBase + n.toNat + 1 > mem.heapLimit := by
  simp only [alloc]; split <;> simp <;> omega

/-! ## The return of a function -/

theorem MemoryState.popFrame_size (mem : MemoryState) (d : Nat) :
    (mem.popFrame d).objects.size = mem.objects.size := by
  simp [popFrame]

/-- An object that does not belong to the frame `d + 1` is unchanged by the return to depth `d`. -/
theorem MemoryState.popFrame_getElem?_of_ne {mem : MemoryState} {d i : Nat} {o : MemoryObject}
    (ho : mem.objects[i]? = some o) (hf : o.frame ≠ some (d + 1)) :
    (mem.popFrame d).objects[i]? = some o := by
  simp [popFrame, ho, hf]

/-- An object of the frame `d + 1` is dead after the return to depth `d`. -/
theorem MemoryState.popFrame_getElem?_of_eq {mem : MemoryState} {d i : Nat} {o : MemoryObject}
    (ho : mem.objects[i]? = some o) (hf : o.frame = some (d + 1)) :
    (mem.popFrame d).objects[i]? = some { o with live := false } := by
  simp [popFrame, ho, hf]

theorem MemoryState.popFrame_bytes (mem : MemoryState) (d : Nat) :
    (mem.popFrame d).bytes = mem.bytes := by simp [popFrame]

theorem MemoryState.popFrame_depth (mem : MemoryState) (d : Nat) :
    (mem.popFrame d).depth = d := by simp [popFrame]

/-! ## Accesses of dead memory -/

/-- No live object holds the byte at `addr`: every object that holds it is dead. -/
@[expose]
def MemoryState.NoLiveAt (mem : MemoryState) (addr : UInt64) : Prop :=
  ∀ o ∈ mem.objects, o.holds addr 1 → o.live = false

theorem MemoryObject.holds_one {o : MemoryObject} {addr : UInt64} {n : Nat} (hn : n ≠ 0)
    (h : o.holds addr n) : o.holds addr 1 := by
  simp only [MemoryObject.holds, decide_eq_true_eq] at h ⊢
  omega

/-- An access of a nonzero number of bytes at an address that no live object holds is UB. -/
theorem MemoryState.checkAccess_dead {mem : MemoryState} {p : Pointer}
    (hdead : mem.NoLiveAt p.address) {n : UInt64} (hn : n ≠ 0) :
    mem.checkAccess p n = .ub none := by
  have hn' : n.toNat ≠ 0 := fun h => hn (UInt64.toNat_inj.mp h)
  have hany : mem.objects.any (fun obj => obj.live && obj.holds p.address n.toNat) = false := by
    rw [Array.any_eq_false']
    intro o ho h
    simp only [Bool.and_eq_true] at h
    simp [hdead o ho (MemoryObject.holds_one hn' h.2)] at h
  simp [checkAccess, hn, hany]

theorem MemoryState.load_dead {mem : MemoryState} {p : Pointer}
    (hdead : mem.NoLiveAt p.address) {n : UInt64} (hn : n ≠ 0) :
    mem.load p n = .ub none := by
  simp [load, checkAccess_dead hdead hn]

theorem MemoryState.loadPoison_dead {mem : MemoryState} {p : Pointer}
    (hdead : mem.NoLiveAt p.address) {n : UInt64} (hn : n ≠ 0) :
    mem.loadPoison p n = .ub none := by
  simp [loadPoison, checkAccess_dead hdead hn]

theorem MemoryState.store_dead {mem : MemoryState} {p : Pointer}
    (hdead : mem.NoLiveAt p.address) (val poison : ByteArray)
    (h : poison.size = val.size) (hn : val.size.toUInt64 ≠ 0) :
    mem.store p val poison h = .ub none := by
  simp [store, checkAccess_dead hdead hn]

/-- A load of an `i8`, `i16`, `i32`, `i64` or pointer at an address that no live object holds is
undefined behavior. -/
theorem MemoryState.llvmLoad_dead {mem : MemoryState} {p : Pointer}
    (hdead : mem.NoLiveAt p.address) (type : TypeAttr)
    (htype : (∃ w s, type.val = .integerType ⟨w, s⟩ ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)) ∨
      ∃ a, type.val = .llvmPointerType a) :
    mem.llvmLoad p type = .ub none := by
  by_cases hnull : p = .null
  · simp [llvmLoad, hnull]
  rcases htype with ⟨w, s, ht, rfl | rfl | rfl | rfl⟩ | ⟨a, ht⟩ <;>
    simp only [llvmLoad, ht, hnull, ite_false] <;>
    simp [load_dead hdead, loadByte, loadPoison_dead hdead]

/-- A store of an `i8`, `i16`, `i32`, `i64` or pointer at an address that no live object holds is
undefined behavior. -/
theorem MemoryState.llvmStore_dead {mem : MemoryState} {p : Pointer}
    (hdead : mem.NoLiveAt p.address) (val : RuntimeValue)
    (hval : (∃ (w : Nat) (v : Data.LLVM.Int w), val = .int w v ∧
        (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)) ∨ ∃ q, val = .addr q) :
    mem.llvmStore p val = .ub none := by
  by_cases hnull : p = .null
  · simp [llvmStore, hnull]
  simp only [llvmStore, hnull, ite_false]
  rcases hval with ⟨w, v, rfl, hw⟩ | ⟨q, rfl⟩
  · rcases hw with rfl | rfl | rfl | rfl <;> cases v <;>
      simp only [storeInt, empoison, storeBits] <;> rw [store_dead hdead] <;>
      first
        | rw [ByteArray.replicate_size]; decide
        | simp only [ByteArray.size, Array.size_ofFn]; decide
  · simp only [storeByte64]; rw [store_dead hdead]; simp

end Veir
