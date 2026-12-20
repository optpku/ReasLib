/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.InverseUpdate.QuadraticForm

/-!
# Matrix product form of the inverse DFP correction

The subtractive rank-one term in the inverse DFP update is the outer product
of the gradient difference `y` multiplied by the current matrix `H` on both
sides, then divided by `yᵀ H y`. The identity holds for arbitrary real square
matrices `H`, since the two factors of the outer product come from the left
and right actions of `H`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5, for the symmetric case.
-/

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
