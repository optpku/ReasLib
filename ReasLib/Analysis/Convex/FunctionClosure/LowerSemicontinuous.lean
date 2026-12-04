module

public import ReasLib.Analysis.Convex.FunctionClosure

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
