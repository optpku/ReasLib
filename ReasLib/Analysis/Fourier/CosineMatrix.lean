module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

public section

namespace Matrix

/-- The explicit real cosine matrix with first column `1 / √n` and remaining columns
`√(2 / n) * cos (((2 * i + 1) * j * π) / (2 * n))` in zero-based `Fin n` coordinates. -/
@[expose] noncomputable def normalizedCosine (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if j.1 = 0 then
      1 / Real.sqrt n
    else
      Real.sqrt ((2 : ℝ) / n) *
        Real.cos (((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n))

/-- The entrywise formula for `normalizedCosine`. -/
theorem normalizedCosine_apply (n : ℕ) (i j : Fin n) :
    normalizedCosine n i j =
      if j.1 = 0 then
        1 / Real.sqrt n
      else
        Real.sqrt ((2 : ℝ) / n) *
          Real.cos (((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)) := by
  rfl

end Matrix
