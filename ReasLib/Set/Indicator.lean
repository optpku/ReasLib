/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.Real.Basic

/-! # Extended-real indicator of a set -/

public section

universe u

namespace Set

variable {E : Type u}

/-- The extended-real indicator of `X` takes value `0` on `X` and `⊤` off `X`. -/
@[expose] noncomputable def indicatorTop (X : Set E) : E → WithTop ℝ :=
  Xᶜ.indicator (fun _ ↦ (⊤ : WithTop ℝ))

/-- The extended-real indicator vanishes at a point of the set. -/
lemma indicatorTop_of_mem (X : Set E) (x : E) (hx : x ∈ X) :
    X.indicatorTop x = 0 := by
  -- Membership in `X` selects the zero branch of the complement indicator.
  have hxCompl : x ∉ Xᶜ := fun hOutside ↦ hOutside hx
  unfold indicatorTop
  exact Set.indicator_of_notMem hxCompl _

/-- The extended-real indicator is `⊤` at a point outside the set. -/
lemma indicatorTop_of_notMem (X : Set E) (x : E) (hx : x ∉ X) :
    X.indicatorTop x = ⊤ := by
  -- Outside `X`, the complement indicator evaluates the constant `⊤` function.
  have hxCompl : x ∈ Xᶜ := hx
  unfold indicatorTop
  exact Set.indicator_of_mem hxCompl _

/-- The zero-or-top extended-real indicator is nonnegative at every point. -/
lemma indicatorTop_nonneg (S : Set E) (x : E) :
    0 ≤ S.indicatorTop x := by
  -- The indicator is zero on the set and top off the set.
  by_cases hx : x ∈ S
  · rw [S.indicatorTop_of_mem x hx]
  · rw [S.indicatorTop_of_notMem x hx]
    exact le_top

/-- The extended-real indicator of an intersection is the sum of the indicators. -/
lemma indicatorTop_inter_eq_add (A B : Set E) (x : E) :
    (A ∩ B).indicatorTop x = A.indicatorTop x + B.indicatorTop x := by
  -- The sum is zero exactly when both membership tests succeed.
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · rw [indicatorTop_of_mem (A ∩ B) x ⟨hxA, hxB⟩, indicatorTop_of_mem _ _ hxA,
        indicatorTop_of_mem _ _ hxB, add_zero]
    · have hx : x ∉ A ∩ B := fun h ↦ hxB h.2
      rw [indicatorTop_of_notMem _ _ hx, indicatorTop_of_notMem _ _ hxB, WithTop.add_top]
  · have hx : x ∉ A ∩ B := fun h ↦ hxA h.1
    rw [indicatorTop_of_notMem _ _ hx, indicatorTop_of_notMem _ _ hxA, WithTop.top_add]

end Set
