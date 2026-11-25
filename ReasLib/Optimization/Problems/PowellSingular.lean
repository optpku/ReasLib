module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

/-- The standard Powell singular objective
`x ↦ (x 0 + 10 * x 1)^2 + 5 * (x 2 - x 3)^2 + (x 1 - 2 * x 2)^4 + 10 * (x 0 - x 3)^4`
on `ℝ⁴`. -/
def powellSingularFunction (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0 + (10 : ℝ) * x 1) ^ (2 : ℕ) +
    (5 : ℝ) * (x 2 - x 3) ^ (2 : ℕ) +
    (x 1 - (2 : ℝ) * x 2) ^ (4 : ℕ) +
    (10 : ℝ) * (x 0 - x 3) ^ (4 : ℕ)
