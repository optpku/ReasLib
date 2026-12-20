/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.Clutter
public import ReasLib.Combinatorics.Blocker

/-!
# Blocking pairs of clutters

A clutter is a family of sets in which no member properly contains another. On a
finite ground set, `SetTransversal.IsBlockingPair` says that the first family is a
clutter and that the second consists of its inclusion-minimal transversals. The
module characterizes membership in the second family and shows that it is itself
a clutter.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.3.
-/

public section

namespace SetTransversal

open Clutter

universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A pair of finite families `(S, T)` is blocking when `S` is a clutter and `T` is
exactly the family of minimal transversals of `S` on the full finite ground set. -/
structure IsBlockingPair (S T : Finset (Finset α)) : Prop where
  /-- The family `S` is a clutter. -/
  left_isClutter : IsClutter S
  /-- The members of `T` are exactly the members of the blocker of `S`. -/
  mem_iff : ∀ U : Finset α, U ∈ T ↔ U ∈ blocker Finset.univ (S : Set (Finset α))

namespace IsBlockingPair

/-- Build a blocking-pair witness from the characterization of the members of `T`. -/
def ofMemIff {S T : Finset (Finset α)} (hS : IsClutter S)
    (h_mem : ∀ U : Finset α, U ∈ T ↔ U ∈ blocker Finset.univ (S : Set (Finset α))) :
    IsBlockingPair S T := ⟨hS, h_mem⟩

/-- The left-hand family in a blocking pair is a clutter on the full finite ground set. -/
theorem left_isClutterOn {S T : Finset (Finset α)} (hST : IsBlockingPair S T) :
    IsClutterOn Finset.univ (S : Set (Finset α)) := hST.left_isClutter.toIsClutterOn

/-- The family `T` in a blocking pair is the blocker of `S` as a set family. -/
theorem blocker_eq {S T : Finset (Finset α)} (hST : IsBlockingPair S T) :
    (T : Set (Finset α)) = blocker Finset.univ (S : Set (Finset α)) := by
  ext U
  exact hST.mem_iff U

/-- Members of the right-hand family are precisely the minimal transversals of `S`. -/
theorem mem_iff_minimal {S T : Finset (Finset α)} (hST : IsBlockingPair S T) (U : Finset α) :
    U ∈ T ↔ Minimal (fun V ↦ IsTransversal Finset.univ (S : Set (Finset α)) V) U := by
  rw [hST.mem_iff, mem_blocker_iff]

/-- The right-hand family in a blocking pair is a clutter on the full finite ground set. -/
theorem right_isClutterOn {S T : Finset (Finset α)} (hST : IsBlockingPair S T) :
    IsClutterOn Finset.univ (T : Set (Finset α)) := by
  simpa [hST.blocker_eq] using (blocker_isClutterOn Finset.univ (S : Set (Finset α)))

/-- The right-hand family in a blocking pair is again a clutter. -/
theorem right_isClutter {S T : Finset (Finset α)} (hST : IsBlockingPair S T) :
    IsClutter T := (isClutter_iff_isClutterOn_univ T).2 hST.right_isClutterOn

end IsBlockingPair

/-- Unfolding specification for `IsBlockingPair`. -/
theorem isBlockingPair_iff {S T : Finset (Finset α)} :
    IsBlockingPair S T ↔ IsClutter S ∧
      ∀ U : Finset α, U ∈ T ↔ U ∈ blocker Finset.univ (S : Set (Finset α)) := by
  constructor
  · intro hST
    exact ⟨hST.left_isClutter, hST.mem_iff⟩
  · rintro ⟨hS, h_mem⟩
    exact IsBlockingPair.ofMemIff hS h_mem

/-- A pair is blocking exactly when `S` is a clutter and `T` consists of its minimal transversals. -/
theorem isBlockingPair_iff_forall_mem {S T : Finset (Finset α)} :
    IsBlockingPair S T ↔ IsClutter S ∧
      ∀ U : Finset α, U ∈ T ↔ Minimal (fun V ↦ IsTransversal Finset.univ (S : Set (Finset α)) V) U := by
  constructor
  · intro hST
    exact ⟨hST.left_isClutter, hST.mem_iff_minimal⟩
  · rintro ⟨hS, h_mem⟩
    exact IsBlockingPair.ofMemIff hS (fun U ↦ by rw [h_mem U, mem_blocker_iff])

end SetTransversal
