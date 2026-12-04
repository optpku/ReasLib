/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.ZMod.Defs

/-!
# Conway's cyclic group presentations

Conway's Fibonacci group has generators indexed modulo a positive integer
`n`, with relations `x_i x_{i+1} = x_{i+2}`. The generalized presentation
equates the ordered product of `r` successive generators starting at
`x_i` with `x_{i+r}`. The module proves these equations for the canonical
generators of the quotient and identifies the case `r = 2` with the
original presentation.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 2.
-/

@[expose] public section

open FreeGroup

namespace Conway

/-- The canonical cyclic relator `x_i x_{i+1} x_{i+2}^{-1}` used in Conway's presentations. -/
def relator (n : ℕ+) (i : ZMod n) : FreeGroup (ZMod n) :=
  of i * of (i + 1) * (of (i + 2))⁻¹

/-- The relator set for Conway's balanced presentation on `n` cyclically indexed generators. -/
def relators (n : ℕ+) : Set (FreeGroup (ZMod n)) :=
  Set.range (relator n)

/-- Conway's group `F_n` is the group presented by cyclically indexed generators
`x_i` with relators `x_i x_{i+1} = x_{i+2}` for all `i : ZMod n`, which reproduces the textbook
list `x₁ x₂ = x₃, ..., x_{n-1} x_n = x₁, x_n x₁ = x₂`. -/
abbrev Group (n : ℕ+) : Type :=
  PresentedGroup (relators n)

/-- Conway's defining relation holds between the canonical generators of `F_n`. -/
-- Proof sketch: `PresentedGroup.one_of_mem` makes the relator word
-- `x_i x_{i+1} x_{i+2}^{-1}` trivial in the quotient, and simplifying that quotient equation
-- recovers the textbook relation `x_i x_{i+1} = x_{i+2}`.
theorem generator_relation (n : ℕ+) (i : ZMod n) :
    (PresentedGroup.of i : Conway.Group n) * PresentedGroup.of (i + 1) = PresentedGroup.of (i + 2) := by
  have h : PresentedGroup.mk (relators n) (relator n i) = (1 : Conway.Group n) :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  have h' : ((PresentedGroup.of i : Conway.Group n) * PresentedGroup.of (i + 1)) *
      (PresentedGroup.of (i + 2))⁻¹ = 1 := by
    simpa [relator, PresentedGroup.of, mul_assoc] using h
  have h'' := congrArg (fun x : Conway.Group n ↦ x * PresentedGroup.of (i + 2)) h'
  simpa [mul_assoc] using h''

end Conway

namespace Conway.Generalized

/-- The cyclic relator `x_i x_{i+1} ... x_{i+r-1} x_{i+r}^{-1}` used in the presentation of
`F_{r,n}`. -/
def relator (r : ℕ) (n : ℕ+) (i : ZMod n) : FreeGroup (ZMod n) :=
  ((List.range r).map fun j ↦ of (i + j)).prod * (of (i + r))⁻¹

/-- The relator set for the cyclic presentation of `F_{r,n}` on generators indexed by `ZMod n`. -/
def relators (r : ℕ) (n : ℕ+) : Set (FreeGroup (ZMod n)) :=
  Set.range (relator r n)

/-- `F_{r,n}` is the group presented by cyclically indexed generators `x_i`
with relators `x_i x_{i+1} ... x_{i+r-1} = x_{i+r}` for all `i` modulo `n`. -/
abbrev Group (r : ℕ) (n : ℕ+) : Type :=
  PresentedGroup (relators r n)

/-- In `F_{r,n}`, the ordered product of the `r` successive canonical generators starting at
`i` equals the generator at `i + r`. -/
-- Proof sketch: `PresentedGroup.one_of_mem` makes the relator word
-- `x_i x_{i+1} ... x_{i+r-1} x_{i+r}^{-1}` trivial in the quotient; multiplying by `x_{i+r}` on
-- the right recovers the defining relation.
theorem generator_relation (r : ℕ) (n : ℕ+) (i : ZMod n) :
    ((List.range r).map fun j ↦ (PresentedGroup.of (i + j) : Group r n)).prod =
      PresentedGroup.of (i + r) := by
  have hrel : PresentedGroup.mk (relators r n) (relator r n i) = (1 : Group r n) :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  have h : ((List.range r).map fun j ↦ (PresentedGroup.of (i + j) : Group r n)).prod *
      (PresentedGroup.of (i + r) : Group r n)⁻¹ = 1 := by
    rw [relator, _root_.map_mul (PresentedGroup.mk (relators r n)),
      _root_.map_inv (PresentedGroup.mk (relators r n)),
      MonoidHom.map_list_prod (PresentedGroup.mk (relators r n)), List.map_map] at hrel
    exact hrel
  have h' := congrArg (fun x : Group r n ↦ x * PresentedGroup.of (i + r)) h
  simpa [mul_assoc] using h'

/-- The generalized relator specializes to Conway's original relator when `r = 2`. -/
theorem relator_two (n : ℕ+) (i : ZMod n) :
    relator 2 n i = Conway.relator n i := by
  rw [relator, show List.range 2 = [0, 1] by rfl, Conway.relator]
  simp

/-- The generalized cyclic relator set specializes to Conway's original relator set when `r = 2`.
-/
theorem relators_two (n : ℕ+) :
    relators 2 n = Conway.relators n := by
  ext w
  constructor <;> rintro ⟨i, rfl⟩
  · exact ⟨i, (relator_two n i).symm⟩
  · exact ⟨i, relator_two n i⟩

/-- The generalized presentation `F_{r,n}` recovers Conway's `F_n` when `r = 2`. -/
theorem group_two (n : ℕ+) : Group 2 n = Conway.Group n := by
  simp [Group, Conway.Group, relators_two n]

end Conway.Generalized
