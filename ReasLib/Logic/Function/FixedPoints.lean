/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.FixedPoints.Defs

/-!
# Fixed points in a set

For a self-map `T`, `fixedPointSetOn D T` consists of the points in `D` satisfying
`T x = x`. For a map `T : D → E` defined on a subset of the ambient type `E`,
`fixedPointsWithin T` is a set in the subtype `D` and compares each output with
the corresponding input in `E`. Both constructions have membership lemmas.
-/

@[expose] public section

universe u

open Function Set

variable {α : Type u}

/-- The fixed points of a self-map that belong to the set `D`. -/
abbrev fixedPointSetOn (D : Set α) (T : α → α) : Set α :=
  D ∩ fixedPoints T

/-- The fixed-point set of `T` in `D` is `D ∩ Function.fixedPoints T`. -/
theorem fixedPointSetOn_eq_inter_fixedPoints (D : Set α) (T : α → α) :
    fixedPointSetOn D T = D ∩ fixedPoints T := rfl

/-- Membership in `fixedPointSetOn D T` means lying in `D` and being fixed by `T`. -/
-- Intersection and fixed-point membership reduce to the displayed conjunction.
@[simp]
theorem mem_fixedPointSetOn_iff {D : Set α} {T : α → α} {x : α} :
    x ∈ fixedPointSetOn D T ↔ x ∈ D ∧ T x = x := by
  exact Iff.rfl

section

variable {E : Type u} {D : Set E}

/-- The fixed points of a map `T : D → E` relative to its domain `D`. -/
def fixedPointsWithin (T : D → E) : Set D :=
  {y | T y = (y : E)}

/-- Membership in `fixedPointsWithin T` means that `T` fixes the point in `D`. -/
-- Proof sketch: unfold `fixedPointsWithin`; the defining predicate is exactly `T y = y`.
@[simp] theorem mem_fixedPointsWithin_iff (T : D → E) {y : D} :
    y ∈ fixedPointsWithin T ↔ T y = (y : E) := by
  -- This is exactly the defining predicate of `fixedPointsWithin`.
  rfl

end
