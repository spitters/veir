module

public import Veir.Interpreter.Memory.Lemmas
import all Veir.Interpreter.Memory
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.ForLean

/-!
# Loads after stores

* `MemoryState.store_eq`: a store checks the access and writes its bytes, `MemoryState.writeBytes`.
* `MemoryState.llvmStore_objects` and `MemoryState.byte_llvmStore_of_ne`: a store of a value changes
  only the `storeBytes` bytes from its address.
* `MemoryState.llvmLoad_llvmStore_same_int` and `MemoryState.llvmLoad_llvmStore_same_ptr`: a load
  returns the value stored at the same address.
* `MemoryState.llvmLoad_llvmStore_disjoint_int` and `MemoryState.llvmLoad_llvmStore_disjoint_ptr`: a
  load is unchanged by a store to other bytes.
-/

public section

namespace Veir

open Veir.Data

/-! ## Bytes -/

private theorem UInt64.add_ofNat_inj {a : UInt64} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : a + i.toUInt64 = a + j.toUInt64) : i = j := by
  have h' : i.toUInt64 = j.toUInt64 := by
    have := congrArg (· - a) h
    simpa [UInt64.add_comm a, UInt64.add_sub_cancel] using this
  have := congrArg UInt64.toNat h'
  simpa [UInt64.toNat_ofNat_of_lt' hi, UInt64.toNat_ofNat_of_lt' hj] using this

theorem ByteArray.mk_ofFn_getElem! (b : ByteArray) (n : Nat) (hn : b.size = n) :
    (⟨Array.ofFn fun i : Fin n => b[i.val]!⟩ : ByteArray) = b := by
  subst hn
  apply ByteArray.ext
  apply Array.ext
  · simp only [Array.size_ofFn]; rfl
  · intro i h1 h2
    simp only [Array.getElem_ofFn]
    rw [getElem!_pos b i h2, ByteArray.getElem_eq_getElem_data]

/-- The bytes that `MemoryState.storeBits` writes for the bits `v`, least significant first. -/
@[expose]
def bitsBytes {w : Nat} (v : BitVec w) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin (w / 8)) => UInt8.ofBitVec (v.extractLsb' (8 * i) 8)⟩

theorem bitsBytes_size {w : Nat} (v : BitVec w) : (bitsBytes v).size = w / 8 := by
  simp [bitsBytes, ByteArray.size]

theorem bitsBytes_getElem! {w : Nat} (v : BitVec w) {i : Nat} (hi : i < w / 8) :
    (bitsBytes v)[i]! = UInt8.ofBitVec (v.extractLsb' (8 * i) 8) := by
  rw [getElem!_pos (bitsBytes v) i (by rw [bitsBytes_size]; exact hi)]
  simp [bitsBytes, ByteArray.getElem_eq_getElem_data]

private theorem foldr_ofFn_extractLsb' {w : Nat} (k : Nat) (v : BitVec w) :
    (List.ofFn fun i : Fin k => UInt8.ofBitVec (v.extractLsb' (8 * i) 8)).foldr
      (fun (b : UInt8) (acc : BitVec w) => acc <<< 8 ||| b.toBitVec.setWidth w) 0 =
      (v.setWidth (8 * k)).setWidth w := by
  induction k generalizing v with
  | zero => ext i hi; simp
  | succ k ih =>
    have hshift : ∀ i : Fin k,
        v.extractLsb' (8 * i.succ.val) 8 = (v >>> 8).extractLsb' (8 * i.val) 8 := by
      intro i
      ext j hj
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_ushiftRight, Fin.val_succ]
      congr 1
      omega
    simp only [List.ofFn_succ, List.foldr_cons, hshift, ih]
    ext i hi
    by_cases h : i < 8
    · simp [h, show i < 8 * (k + 1) by omega]
    · simp [h, show 8 + (i - 8) = i by omega,
        show (i - 8 < 8 * k) = (i < 8 * (k + 1)) by simp only [eq_iff_iff]; omega]

/-- Reading back the bytes of `v` gives `v`. -/
theorem toBitVecLE_bitsBytes {w : Nat} (hw : w % 8 = 0) (v : BitVec w) :
    (bitsBytes v).toBitVecLE w = v := by
  rw [ByteArray.toBitVecLE_eq_foldr]
  simp only [bitsBytes, Array.toList_ofFn, foldr_ofFn_extractLsb']
  ext i hi
  simp [show i < 8 * (w / 8) by omega, BitVec.getLsbD_eq_getElem hi]

theorem bitsBytes_eq_toByteArrayLE (v : BitVec 64) :
    bitsBytes v = (UInt64.ofBitVec v).toByteArrayLE := by
  unfold bitsBytes UInt64.toByteArrayLE
  congr 1

theorem UInt64.toBitVecLE_toByteArrayLE (u : UInt64) :
    u.toByteArrayLE.toBitVecLE 64 = u.toBitVec := by
  have := toBitVecLE_bitsBytes (by decide) u.toBitVec
  rwa [bitsBytes_eq_toByteArrayLE] at this

theorem UInt64.toUInt64LE_toByteArrayLE (u : UInt64) : u.toByteArrayLE.toUInt64LE! = u := by
  rw [← UInt64.toBitVec_inj]
  refine Eq.trans ?_ (UInt64.toBitVecLE_toByteArrayLE u)
  simp only [ByteArray.toBitVecLE_eq_foldr, ByteArray.toUInt64LE!, UInt64.toByteArrayLE,
    ByteArray.size, ByteArray.get!]
  ext i hi
  simp [-UInt64.toUInt64_toUInt8]
  grind

/-! ## Stores as writes of bytes -/

/-- The bytes after writing `val`, with the poison bits `poison`, from `addr`. -/
@[expose]
def MemoryState.writeBytes (bytes : Std.ExtHashMap UInt64 MemoryByte) (addr : UInt64)
    (val poison : ByteArray) : Std.ExtHashMap UInt64 MemoryByte :=
  (List.range val.size).foldl (fun bs i => bs.insert (addr + i.toUInt64) ⟨val[i]!, poison[i]!⟩) bytes

private theorem foldl_attach_eq {α β : Type} {l : List α} (init : β) (g : β → α → β)
    (F : β → {x // x ∈ l} → β) (hF : ∀ b x, F b x = g b x.1) :
    l.attach.foldl F init = l.foldl g init := by
  rw [← List.foldl_attach (f := g)]
  exact congrArg (fun F => List.foldl F init l.attach) (funext fun b => funext fun x => hF b x)

/-- A store checks the access and writes its bytes. -/
theorem MemoryState.store_eq (mem : MemoryState) (p : Pointer) (val poison : ByteArray)
    (h : poison.size = val.size) :
    mem.store p val poison h = (do
      mem.checkAccess p val.size.toUInt64
      return { mem with bytes := writeBytes mem.bytes p.address val poison }) := by
  simp only [store, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rw [List.forIn'_pure_yield_eq_foldl, foldl_attach_eq (g := fun bs i =>
    bs.insert (p.address + i.toUInt64) ⟨val[i]!, poison[i]!⟩)]
  · simp only [pure_bind, writeBytes, Std.Legacy.Range.size, List.range_eq_range']
    simp
  · rintro b ⟨a, ha⟩
    simp only [List.mem_range'] at ha
    have h1 : a < val.size := by simp [Std.Legacy.Range.size] at ha; omega
    have h2 : a < poison.size := by omega
    simp [getElem!_pos val a h1, getElem!_pos poison a h2]

theorem MemoryState.store_ok {mem : MemoryState} {p : Pointer} {val poison : ByteArray}
    {h : poison.size = val.size} (hc : mem.checkAccess p val.size.toUInt64 = .ok ()) :
    mem.store p val poison h =
      .ok { mem with bytes := writeBytes mem.bytes p.address val poison } := by
  rw [store_eq, hc]; rfl

theorem MemoryState.store_ok_inv {mem mem' : MemoryState} {p : Pointer} {val poison : ByteArray}
    {h : poison.size = val.size} (hs : mem.store p val poison h = .ok mem') :
    mem.checkAccess p val.size.toUInt64 = .ok () ∧
      mem' = { mem with bytes := writeBytes mem.bytes p.address val poison } := by
  rw [store_eq] at hs
  grind

private theorem getD_foldl_insert_of_ne {bytes : Std.ExtHashMap UInt64 MemoryByte}
    (l : List Nat) (k : Nat → UInt64) (v : Nat → MemoryByte) {a : UInt64} {d : MemoryByte}
    (h : ∀ i ∈ l, k i ≠ a) :
    (l.foldl (fun bs i => bs.insert (k i) (v i)) bytes).getD a d = bytes.getD a d := by
  induction l generalizing bytes with
  | nil => rfl
  | cons i l ih => grind

private theorem getD_foldl_insert_of_mem {bytes : Std.ExtHashMap UInt64 MemoryByte}
    (l : List Nat) (k : Nat → UInt64) (v : Nat → MemoryByte) {i : Nat} {d : MemoryByte}
    (hi : i ∈ l) (hnd : l.Nodup) (hk : ∀ j ∈ l, k j = k i → j = i) :
    (l.foldl (fun bs i => bs.insert (k i) (v i)) bytes).getD (k i) d = v i := by
  induction l generalizing bytes with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [getD_foldl_insert_of_ne] <;> grind
    · exact ih hi' (List.nodup_cons.mp hnd).2 (fun j' hj' => hk j' (List.mem_cons_of_mem _ hj'))

/-- A byte that a write covers. -/
theorem MemoryState.byte_writeBytes_at (mem : MemoryState) (addr : UInt64) (val poison : ByteArray)
    {i : Nat} (hi : i < val.size) (hsize : val.size ≤ 2 ^ 64) :
    ({ mem with bytes := writeBytes mem.bytes addr val poison } : MemoryState).byte
      (addr + i.toUInt64) = ⟨val[i]!, poison[i]!⟩ :=
  getD_foldl_insert_of_mem (List.range val.size) (fun i => addr + i.toUInt64)
    (fun i => ⟨val[i]!, poison[i]!⟩) (List.mem_range.mpr hi) List.nodup_range
    (fun j hj heq => UInt64.add_ofNat_inj (by have := List.mem_range.mp hj; omega) (by omega) heq)

/-- A byte that a write does not cover. -/
theorem MemoryState.byte_writeBytes_of_ne (mem : MemoryState) (addr : UInt64)
    (val poison : ByteArray) {a : UInt64} (h : ∀ i < val.size, addr + i.toUInt64 ≠ a) :
    ({ mem with bytes := writeBytes mem.bytes addr val poison } : MemoryState).byte a =
      mem.byte a :=
  getD_foldl_insert_of_ne _ _ _ fun i hi => h i (List.mem_range.mp hi)

/-- A load of the bytes that a store wrote returns them, with their poison bits. -/
theorem MemoryState.load_store_bytes {mem mem' : MemoryState} {p : Pointer} {val poison : ByteArray}
    {h : poison.size = val.size} (hst : mem.store p val poison h = .ok mem') {n : UInt64}
    (hn : n.toNat = val.size) :
    mem'.load p n = .ok val ∧ mem'.loadPoison p n = .ok poison := by
  obtain ⟨hc, rfl⟩ := store_ok_inv hst
  have hc' : ({ mem with bytes := writeBytes mem.bytes p.address val poison } :
      MemoryState).checkAccess p n = .ok () := by
    rw [← hn] at hc; simpa [checkAccess] using hc
  have hb (i : Fin n.toNat) := byte_writeBytes_at mem p.address val poison
    (i := i.val) (by omega) (by have := n.toNat_lt; omega)
  constructor
  · simp only [load, hc', Interp.bind_ok, hb, ByteArray.mk_ofFn_getElem! val _ hn.symm,
      Interp.pure_eq]
  · simp only [loadPoison, hc', Interp.bind_ok, hb,
      ByteArray.mk_ofFn_getElem! poison _ (h.trans hn.symm), Interp.pure_eq]

theorem storeBits_eq (mem : MemoryState) (p : Pointer) {w : Nat} (val poison : BitVec w) :
    mem.storeBits p val poison =
      mem.store p (bitsBytes val) (bitsBytes poison) (by simp [bitsBytes_size]) := by
  unfold MemoryState.storeBits bitsBytes; rfl

/-- A store of an `i8`, `i16`, `i32` or `i64` value is a store of its bytes with no poison bit. -/
theorem MemoryState.llvmStore_int_val {mem : MemoryState} {p : Pointer} {n : Nat} {v : BitVec n}
    (hnull : p ≠ .null) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) :
    mem.llvmStore p (.int n (.val v)) =
      mem.store p (bitsBytes v) (bitsBytes (0#n)) (by simp [bitsBytes_size]) := by
  simp only [llvmStore, hnull, ite_false, storeInt, storeBits_eq]
  rcases hn with rfl | rfl | rfl | rfl <;>
    dsimp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] <;> grind

/-! ## The bytes that a store of a value writes -/

/-- The number of bytes that `MemoryState.llvmStore` writes for a value. An integer takes the
fewest whole bytes that hold it, and the lanes of a vector follow each other. -/
@[expose]
def storeBytes : RuntimeValue → Nat
  | .int w _ => (w + 7) / 8
  | .byte w _ => w / 8
  | .addr _ => 8
  | .vec w lanes => lanes.size * (w / 8)
  | _ => 0

/-- `mem'` is `mem` but for the `n` bytes from `addr`. -/
private def MemoryState.EqExcept (mem mem' : MemoryState) (addr : UInt64) (n : Nat) : Prop :=
  (mem'.objects = mem.objects ∧ mem'.globals = mem.globals ∧ mem'.heapLimit = mem.heapLimit ∧
    mem'.depth = mem.depth) ∧
  ∀ a, (∀ j < n, addr + j.toUInt64 ≠ a) → mem'.byte a = mem.byte a

private theorem MemoryState.store_eqExcept {mem mem' : MemoryState} {p : Pointer}
    {val poison : ByteArray} {h : poison.size = val.size}
    (hs : mem.store p val poison h = .ok mem') : mem.EqExcept mem' p.address val.size := by
  obtain ⟨-, rfl⟩ := store_ok_inv hs
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun a ha => byte_writeBytes_of_ne mem p.address val poison ha⟩

private theorem MemoryState.storeInt_eqExcept {mem mem' : MemoryState} {p : Pointer} {n : Nat}
    {v : Data.LLVM.Int n} (hs : mem.storeInt p v = .ok mem') :
    mem.EqExcept mem' p.address ((n + 7) / 8) := by
  cases v with
  | val v =>
    simp only [storeInt, storeBits_eq] at hs
    simpa [bitsBytes_size] using store_eqExcept hs
  | poison =>
    simp only [storeInt, empoison] at hs
    simpa using store_eqExcept hs

private theorem MemoryState.foldlM_storeInt_eqExcept {p : Pointer} {n : Nat} (hn : n % 8 = 0)
    {size : Nat} (l : List (Data.LLVM.Int n × Nat)) (hl : ∀ x ∈ l, x.2 < size) :
    ∀ {mem mem' : MemoryState},
      l.foldlM (fun mem (lane, i) => mem.storeInt (p.lane (n / 8) i) lane) mem = Interp.ok mem' →
      mem.EqExcept mem' p.address (size * (n / 8)) := by
  induction l with
  | nil =>
    intro mem mem' hs
    simp only [List.foldlM_nil, Interp.pure_eq, Interp.ok.injEq] at hs
    subst hs
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  | cons x l ih =>
    intro mem mem' hs
    rw [List.foldlM_cons, Interp.bind_eq_ok_iff] at hs
    obtain ⟨m, h1, h2⟩ := hs
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := storeInt_eqExcept h1
    obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h2
    refine ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩, fun a ha => ?_⟩
    refine (b5 a ha).trans (a5 a fun j hj => ?_)
    have hx := hl x (List.mem_cons_self ..)
    have hlt : x.2 * (n / 8) + j < size * (n / 8) :=
      calc x.2 * (n / 8) + j < x.2 * (n / 8) + n / 8 := by omega
        _ = (x.2 + 1) * (n / 8) := by rw [Nat.succ_mul]
        _ ≤ size * (n / 8) := Nat.mul_le_mul_right _ hx
    have := ha _ hlt
    simpa [Data.Pointer.lane, UInt64.add_assoc] using this

private theorem MemoryState.llvmStore_eqExcept {mem mem' : MemoryState} {p : Pointer}
    {v : RuntimeValue} (hs : mem.llvmStore p v = .ok mem') :
    mem.EqExcept mem' p.address (storeBytes v) := by
  unfold llvmStore at hs
  split at hs
  · cases hs
  split at hs
  · exact storeInt_eqExcept hs
  · simpa [storeBytes] using store_eqExcept hs
  · simpa [storeBytes] using store_eqExcept hs
  · simpa [storeBytes] using store_eqExcept hs
  · split at hs
    · cases hs
    · rename_i n lanes hn
      rw [← Array.foldlM_toList] at hs
      exact foldlM_storeInt_eqExcept (by omega) _ (by grind) hs
  · cases hs

/-- A store leaves the objects, the symbols, the heap limit and the depth unchanged. -/
theorem MemoryState.llvmStore_objects {mem mem' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (hs : mem.llvmStore p v = .ok mem') :
    mem'.objects = mem.objects ∧ mem'.globals = mem.globals ∧ mem'.heapLimit = mem.heapLimit ∧
      mem'.depth = mem.depth :=
  (llvmStore_eqExcept hs).1

/-- A store leaves every byte outside the `storeBytes v` bytes from `p` unchanged. -/
theorem MemoryState.byte_llvmStore_of_ne {mem mem' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (hs : mem.llvmStore p v = .ok mem') {a : UInt64}
    (h : ∀ j < storeBytes v, p.address + j.toUInt64 ≠ a) : mem'.byte a = mem.byte a :=
  (llvmStore_eqExcept hs).2 a h

/-! ## Accesses -/

/-- A successful access of a nonzero number of bytes lies inside a live object. -/
theorem MemoryState.checkAccess_ok_holds {mem : MemoryState} {p : Pointer} {n : UInt64}
    (hc : mem.checkAccess p n = .ok ()) (hn : n ≠ 0) :
    ∃ o ∈ mem.objects, o.live = true ∧ o.holds p.address n.toNat := by
  simp only [checkAccess, hn, ite_false] at hc
  split at hc
  · rename_i hany
    obtain ⟨o, ho, h⟩ := Array.any_eq_true'.mp hany
    simp only [Bool.and_eq_true] at h
    exact ⟨o, ho, h.1, h.2⟩
  · cases hc

/-- An access that lies inside a live object is allowed. -/
theorem MemoryState.checkAccess_ok_of_holds {mem : MemoryState} {p : Pointer} {n : UInt64}
    {o : MemoryObject} (ho : o ∈ mem.objects) (hl : o.live = true)
    (hh : o.holds p.address n.toNat) : mem.checkAccess p n = .ok () := by
  have : mem.objects.any (fun obj => obj.live && obj.holds p.address n.toNat) = true :=
    Array.any_eq_true'.mpr ⟨o, ho, by simp [hl, hh]⟩
  by_cases hn : n = 0 <;> simp [checkAccess, hn, this]

/-- `checkAccess` depends only on the objects. -/
theorem MemoryState.checkAccess_congr {m₁ m₂ : MemoryState} (h : m₁.objects = m₂.objects)
    (p : Pointer) (n : UInt64) : m₁.checkAccess p n = m₂.checkAccess p n := by
  simp only [checkAccess, h]

/-- A load depends only on the access check and on the bytes that it reads. -/
theorem MemoryState.load_congr {m₁ m₂ : MemoryState} {p : Pointer} {n : UInt64}
    (h : m₁.checkAccess p n = m₂.checkAccess p n)
    (hb : ∀ i < n.toNat, m₁.byte (p.address + i.toUInt64) = m₂.byte (p.address + i.toUInt64)) :
    m₁.load p n = m₂.load p n := by
  simp only [load, h, fun i : Fin n.toNat => hb i.val i.isLt]

theorem MemoryState.loadPoison_congr {m₁ m₂ : MemoryState} {p : Pointer} {n : UInt64}
    (h : m₁.checkAccess p n = m₂.checkAccess p n)
    (hb : ∀ i < n.toNat, m₁.byte (p.address + i.toUInt64) = m₂.byte (p.address + i.toUInt64)) :
    m₁.loadPoison p n = m₂.loadPoison p n := by
  simp only [loadPoison, h, fun i : Fin n.toNat => hb i.val i.isLt]

/-! ## Loads after a store to the same address -/

/-- `hasPoison` of a mask of zero bytes is `false`. -/
theorem MemoryState.hasPoison_of_zero {mem : MemoryState} {p : Pointer} {n : UInt64}
    {mask : ByteArray} (hl : mem.loadPoison p n = .ok mask)
    (hz : ∀ (j : Nat) (hj : j < mask.size), mask[j] = 0) : mem.hasPoison p n = .ok false := by
  rw [hasPoison_eq, hl]
  simp only [Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq, List.any_eq_false]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := hz j (by simpa using hj)
  rw [ByteArray.getElem_eq_getElem_data] at this
  simp [this]

theorem bitsBytes_zero_getElem {w : Nat} (j : Nat) (hj : j < (bitsBytes (0#w)).size) :
    (bitsBytes (0#w))[j] = 0 := by
  simp [bitsBytes, ByteArray.getElem_eq_getElem_data]

/-- A load of an `i8`, `i16`, `i32` or `i64` returns the value that was stored at the address. -/
theorem MemoryState.llvmLoad_llvmStore_same_int {mem mem' : MemoryState} {p : Pointer} {w : Nat}
    {v : BitVec w} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hst : mem.llvmStore p (.int w (.val v)) = .ok mem') {ty : TypeAttr}
    {sg : IntegerType.Signedness} (hty : ty.val = .integerType ⟨w, sg⟩) :
    mem'.llvmLoad p ty = .ok (.int w (.val v)) := by
  by_cases hnull : p = .null
  · simp [llvmStore, hnull] at hst
  rw [llvmStore_int_val hnull hw] at hst
  have hn : ((w / 8).toUInt64).toNat = (bitsBytes v).size := by
    rcases hw with rfl | rfl | rfl | rfl <;> simp [bitsBytes_size]
  obtain ⟨hl, hp⟩ := load_store_bytes hst hn
  have hz := hasPoison_of_zero hp bitsBytes_zero_getElem
  have hv := toBitVecLE_bitsBytes (by omega) v
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.toUInt64_eq, UInt64.reduceOfNat] at hl hz <;>
    simp only [llvmLoad, hty, hnull, ite_false, hl, hz, Interp.bind_ok, Bool.false_eq_true,
      Interp.pure_eq, hv]
  · rw [bitsBytes_getElem! v (by decide)]
    simp [UInt8.toNat_ofBitVec]
  · rw [bitsBytes_eq_toByteArrayLE, UInt64.toUInt64LE_toByteArrayLE]
    simp

/-- A 64-bit load returns the bits that were stored at the address, poison bits included. -/
theorem MemoryState.loadByte64_storeByte64 {mem mem' : MemoryState} {p : Pointer}
    {b : Data.LLVM.Byte 64} (hst : mem.storeByte64 p b = .ok mem') :
    mem'.loadByte p 64 = .ok b := by
  obtain ⟨hl, hp⟩ := load_store_bytes hst (n := 8) (by simp)
  simp only [loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false,
    show ((64 / 8 : Nat).toUInt64) = 8 from rfl, hl, hp, Interp.bind_ok, Interp.pure_eq,
    UInt64.toBitVecLE_toByteArrayLE, Interp.ok.injEq]
  obtain ⟨val, poison, h⟩ := b
  simp only [Data.LLVM.Byte.mk.injEq, and_true]
  ext i hi
  have := congrArg (·[i]) h
  grind

/-- A load of a pointer returns the pointer that was stored at the address, as the memory decodes
it. -/
theorem MemoryState.llvmLoad_llvmStore_same_ptr {mem mem' : MemoryState} {p : Pointer}
    {q : Data.LLVM.Ptr} (hst : mem.llvmStore p (.addr q) = .ok mem') {ty : TypeAttr}
    {a : LLVM.PointerType} (hty : ty.val = .llvmPointerType a) :
    mem'.llvmLoad p ty = .ok (.addr (mem'.ptrOfByte q.toByte)) := by
  by_cases hnull : p = .null
  · simp [llvmStore, hnull] at hst
  simp only [llvmStore, hnull, ite_false] at hst
  simp only [llvmLoad, hty, hnull, ite_false, loadByte64_storeByte64 hst, Interp.bind_ok,
    Interp.pure_eq]

theorem MemoryState.ptrOfByte_toByte (mem : MemoryState) (q : Data.LLVM.Ptr) :
    mem.ptrOfByte q.toByte = q := by
  cases q <;>
    simp [ptrOfByte, decode, Data.LLVM.Ptr.toByte, Data.LLVM.Byte.toUInt64,
      Data.LLVM.Byte.allPoison]

/-! ## Loads after a store to other bytes -/

/-- A load of an `i8`, `i16`, `i32` or `i64` depends only on the access check and on the bytes that
it reads. -/
theorem MemoryState.llvmLoad_congr_int {m₁ m₂ : MemoryState} {p : Pointer} {type : TypeAttr}
    {w : Nat} {sg : IntegerType.Signedness} (hty : type.val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (h : m₁.checkAccess p (w / 8).toUInt64 = m₂.checkAccess p (w / 8).toUInt64)
    (hb : ∀ i < w / 8, m₁.byte (p.address + i.toUInt64) = m₂.byte (p.address + i.toUInt64)) :
    m₁.llvmLoad p type = m₂.llvmLoad p type := by
  have hn : ((w / 8).toUInt64).toNat = w / 8 := by rcases hw with rfl | rfl | rfl | rfl <;> rfl
  have hl := load_congr h (hn.symm ▸ hb)
  have hp : m₁.hasPoison p (w / 8).toUInt64 = m₂.hasPoison p (w / 8).toUInt64 := by
    simp only [hasPoison, loadPoison_congr h (hn.symm ▸ hb)]
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.toUInt64_eq, UInt64.reduceOfNat] at hl hp <;>
    simp only [llvmLoad, hty, hl, hp]

/-- A load of a pointer depends only on the access check and on the 8 bytes that it reads. -/
theorem MemoryState.llvmLoad_congr_ptr {m₁ m₂ : MemoryState} {p : Pointer} {type : TypeAttr}
    {a : LLVM.PointerType} (hty : type.val = .llvmPointerType a)
    (h : m₁.checkAccess p 8 = m₂.checkAccess p 8)
    (hb : ∀ i < 8, m₁.byte (p.address + i.toUInt64) = m₂.byte (p.address + i.toUInt64)) :
    m₁.llvmLoad p type = m₂.llvmLoad p type := by
  simp only [llvmLoad, hty, loadByte, show ((64 / 8 : Nat).toUInt64) = 8 from rfl,
    load_congr h hb, loadPoison_congr h hb, ptrOfByte, decode]

/-- A store to other bytes than those of an integer leaves a load of the integer unchanged. -/
theorem MemoryState.llvmLoad_llvmStore_disjoint_int {mem mem' : MemoryState} {p q : Pointer}
    {v : RuntimeValue} (hs : mem.llvmStore p v = .ok mem') {type : TypeAttr} {w : Nat}
    {sg : IntegerType.Signedness} (hty : type.val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hdisj : ∀ i < w / 8, ∀ j < storeBytes v, p.address + j.toUInt64 ≠ q.address + i.toUInt64) :
    mem'.llvmLoad q type = mem.llvmLoad q type :=
  llvmLoad_congr_int hty hw (checkAccess_congr (llvmStore_objects hs).1 _ _)
    fun i hi => byte_llvmStore_of_ne hs (hdisj i hi)

/-- A store to other bytes than those of a pointer leaves a load of the pointer unchanged. -/
theorem MemoryState.llvmLoad_llvmStore_disjoint_ptr {mem mem' : MemoryState} {p q : Pointer}
    {v : RuntimeValue} (hs : mem.llvmStore p v = .ok mem') {type : TypeAttr}
    {a : LLVM.PointerType} (hty : type.val = .llvmPointerType a)
    (hdisj : ∀ i < 8, ∀ j < storeBytes v, p.address + j.toUInt64 ≠ q.address + i.toUInt64) :
    mem'.llvmLoad q type = mem.llvmLoad q type :=
  llvmLoad_congr_ptr hty (checkAccess_congr (llvmStore_objects hs).1 _ _)
    fun i hi => byte_llvmStore_of_ne hs (hdisj i hi)

end Veir
