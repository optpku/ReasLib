/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate formulas for real ℓ²

The inner product of two real square-summable families on an arbitrary index
type is the sum of their pointwise products. For a real square-summable
sequence indexed by the natural numbers, the norm is the square root of the
sum of its squared coordinates.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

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
