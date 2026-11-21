module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt

public section

open scoped BigOperators ENNReal

namespace lp

-- Expand the Hilbert sum and simplify the real inner product on each coordinate.
/-- In real `ℓ²(I)`, the inner product is the sum of the pointwise products of the coordinates. -/
theorem inner_eq_tsum_mul {I : Type*} (ξ η : lp (fun _ : I ↦ ℝ) 2) :
    inner ℝ ξ η = ∑' j, ξ j * η j := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun j ↦ by rw [RCLike.inner_apply', RCLike.conj_to_real]

end lp

namespace RealL2

/-- The norm of a real square-summable sequence is the square root of the sum of its squares. -/
theorem norm_eq_sqrt_tsum_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖f‖ = Real.sqrt (∑' j, (f j) ^ (2 : ℕ)) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  calc
    ‖f‖ = (∑' j, ‖f j‖ ^ ((2 : ℝ≥0∞).toReal : ℝ)) ^ (1 / ((2 : ℝ≥0∞).toReal : ℝ)) := by
      simpa using lp.norm_eq_tsum_rpow hp f
    _ = Real.sqrt (∑' j, ‖f j‖ ^ (2 : ℕ)) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    _ = Real.sqrt (∑' j, (f j) ^ (2 : ℕ)) := by
      congr with j
      rw [Real.norm_eq_abs, sq_abs]

end RealL2
