module

public import ReasLib.Optimization.DFP.InverseUpdate.QuadraticForm

@[expose] public section

namespace Matrix
open scoped Matrix

/-- The row and column factors in the inverse DFP correction can be written as
a matrix sandwich, including when the initial matrix is not symmetric. -/
theorem inverseDFPUpdate_eq_sandwich {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (s y : ι → ℝ) :
    inverseDFPUpdate H s y =
      H + (s ⬝ᵥ y)⁻¹ • vecMulVec s s - (y ⬝ᵥ (H *ᵥ y))⁻¹ • (H * vecMulVec y y * H) := by
  rw [mul_vecMulVec, vecMulVec_mul, inverseDFPUpdate_def]
  abel

end Matrix
