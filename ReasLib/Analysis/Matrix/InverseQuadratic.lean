module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

/-!
# Quadratic forms of a positive definite matrix and its inverse

For a positive definite real matrix `B`, the product of the quadratic forms of
`B` and `B⁻¹` at a vector `g` is at least the square of the Euclidean dot product
of `g` with itself.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

namespace Matrix.PosDef

/-- For a positive-definite real matrix `B`, the square of the self-dot product of any vector
`g` is bounded above by the product of the quadratic forms of `B` and `B⁻¹` at `g`. -/
public theorem dotProduct_self_sq_le_mulVec_mulVec_inv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (g : ι → ℝ) :
    (dotProduct g g) ^ 2 ≤
      dotProduct g (B.mulVec g) * dotProduct g ((B⁻¹).mulVec g) := by
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.1
  have hbil_nonneg : ∀ x, 0 ≤ Matrix.toBilin' B x x := by
    intro x
    simpa only [Matrix.toBilin'_apply', star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg x
  have hmul_inv : B.mulVec ((B⁻¹).mulVec g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit),
      Matrix.one_mulVec]
  have hbil_symm : (Matrix.toBilin' B).IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr hB_symm
  have hcs := (Matrix.toBilin' B).apply_sq_le_of_symm hbil_nonneg
    (LinearMap.BilinForm.isSymm_iff.mp hbil_symm) g ((B⁻¹).mulVec g)
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.toBilin'_apply', hmul_inv,
    dotProduct_comm ((B⁻¹).mulVec g) g] at hcs
  exact hcs

end Matrix.PosDef
