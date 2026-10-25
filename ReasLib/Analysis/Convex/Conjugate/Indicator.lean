/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.SupportFunction

@[expose] public section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The Fenchel conjugate of the extended indicator of a set is its support function
on the algebraic dual. -/
theorem conjugate_function_extendedIndicator_eq_support_function (C : Set E) :
    conjugate_function (δ_ C) = SupportFunction.support_function C := by
  funext y
  rw [conjugate_function_apply, SupportFunction.support_function_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro r ⟨x, rfl⟩
    by_cases hx : x ∈ C
    · simpa [extendedIndicator, hx] using
        (le_sSup ⟨x, hx, rfl⟩ :
          (y x : EReal) ≤ sSup ((fun x : E ↦ (y x : EReal)) '' C))
    · simp [extendedIndicator, hx]
  · refine sSup_le ?_
    rintro r ⟨x, hx, rfl⟩
    exact le_sSup (Set.mem_range.mpr ⟨x, by simp [extendedIndicator, hx]⟩)

/-- At every algebraic dual vector, the Fenchel conjugate of the extended indicator
of a set equals the value of its support function. -/
theorem conjugate_function_extendedIndicator_apply_eq_support_function (C : Set E)
    (y : Module.Dual ℝ E) :
    conjugate_function (δ_ C) y = SupportFunction.support_function C y := by
  simpa using congrFun (conjugate_function_extendedIndicator_eq_support_function C) y
