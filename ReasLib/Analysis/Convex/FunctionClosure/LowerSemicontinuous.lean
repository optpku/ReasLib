/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure

/-!
# Convex closure and lower semicontinuous closure

On a finite-dimensional real coordinate space, the convex-function closure
and the extended-real lower semicontinuous closure coincide for every
extended-real-valued function. Both give the lower semicontinuous hull when
the function never takes the value `⊥`. If it takes `⊥` anywhere, both give
the constant `⊥` function.
-/

@[expose] public section

/-- The coordinate convex closure agrees with the extended-real lower semicontinuous closure.
Both use the lower semicontinuous hull when the function avoids bottom and are constant bottom
otherwise. -/
theorem convexFunctionClosure_eq_lowerSemicontinuousClosure {n : ℕ}
    (f : (Fin n → ℝ) → EReal) :
    convexFunctionClosure f = ERealFunction.lowerSemicontinuousClosure f := by
  classical
  by_cases h : ∀ x, f x ≠ (⊥ : EReal)
  · rw [ERealFunction.lowerSemicontinuousClosure_eq_envelope_of_no_bot f h]
    simp [convexFunctionClosure, h, lowerSemicontinuousHull_eq_envelope]
  · obtain ⟨x, hx⟩ := not_forall.mp h
    rw [ERealFunction.lowerSemicontinuousClosure_eq_bot_of_exists_bot f ⟨x, not_not.mp hx⟩]
    simp [convexFunctionClosure, h]
