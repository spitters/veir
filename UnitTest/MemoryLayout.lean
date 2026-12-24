import Veir.Interpreter.Memory

/-!
  Objects are laid out past every other object: the first lands right past
  the arena, and the next follows it with a guard byte, aligned.
-/

open Veir

/- Allocate, and return the new state with the object's address. -/
private def allocated (mem : MemoryState) (size : UInt64) : Option (MemoryState × UInt64) :=
  match mem.alloc size with
  | .ok (mem, p) => some (mem, p.address)
  | _ => none

#guard (allocated .empty 4).map (·.2) = some 0x10000
#guard ((allocated .empty 4).bind fun (m, _) => allocated m 4).map (·.2) = some 0x10010

/- The guard byte after an object may be the last address, but no further. -/
#guard (allocated .empty (0 - 0x10000 - 1)).isSome
#guard (allocated .empty (0 - 0x10000)).isNone

/- Nor may it lie past the heap limit. -/
#guard (allocated { MemoryState.empty with heapLimit := 0x10005 } 4).isSome
#guard (allocated { MemoryState.empty with heapLimit := 0x10004 } 4).isNone

/-!
  The return of a function kills the stack objects of its frame, and no others.
-/

/- Allocate 8 bytes in `frame`, return to depth 0, and test whether the object is accessible. -/
private def liveAfterReturn (frame : Option Nat) : Option Bool :=
  match MemoryState.empty.alloc 8 frame with
  | .ok (mem, p) => some (((mem.popFrame 0).load p 8) matches .ok _)
  | _ => none

#guard liveAfterReturn (some 1) = some false
#guard liveAfterReturn (some 0) = some true
#guard liveAfterReturn none = some true

/- A dead object keeps its addresses: the next object lies past it. -/
#guard (match MemoryState.empty.alloc 4 (some 1) with
  | .ok (mem, _) => (allocated (mem.popFrame 0) 4).map (·.2)
  | _ => none) = some 0x10010
