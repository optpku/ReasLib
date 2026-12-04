/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

/-!
# Cauchy–Schwarz for positive definite matrices

A real positive definite matrix `A` induces the inner product `xᵀ A y`.
The squared mixed term is bounded by the product of `xᵀ A x` and `yᵀ A y`.
The Euclidean-space formulation bounds `|xᵀ A y|` by the product of the
square roots of the two quadratic values.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

open scoped Matrix

universe u

namespace Matrix.PosDef

/-- Cauchy–Schwarz for the weighted inner product induced by a real positive-definite matrix. -/
theorem dotProduct_mulVec_sq_le {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (x y : n → ℝ) :
    (x ⬝ᵥ (H *ᵥ y)) ^ 2 ≤
      (x ⬝ᵥ (H *ᵥ x)) * (y ⬝ᵥ (H *ᵥ y)) := by
  classical
  have hnonneg : ∀ z : n → ℝ, 0 ≤ Matrix.toBilin' H z z := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp
    · rw [Matrix.toBilin'_apply']
      have hpos : 0 < z ⬝ᵥ (H *ᵥ z) := by
        simpa using hH.dotProduct_mulVec_pos hz
      exact hpos.le
  have hsymm : LinearMap.IsSymm (Matrix.toBilin' H) := by
    apply LinearMap.BilinForm.isSymm_iff.mp
    exact Matrix.isSymm_toBilin'_iff_isSymm.mpr
      (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian)
  simpa only [Matrix.toBilin'_apply'] using
    (Matrix.toBilin' H).apply_sq_le_of_symm hnonneg hsymm x y

/-- For a real positive-definite matrix `A`, the absolute mixed term `|xᵀ A y|` is bounded by
the product of the square roots of the quadratic values `xᵀ A x` and `yᵀ A y`. -/
theorem abs_dotProduct_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |dotProduct x (A.mulVec y)| ≤
      Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y)) := by
  have hxx : 0 ≤ dotProduct x (A.mulVec x) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  rw [← Real.sqrt_mul hxx]
  exact Real.abs_le_sqrt (hA.dotProduct_mulVec_sq_le (WithLp.ofLp x) (WithLp.ofLp y))

end Matrix.PosDef
