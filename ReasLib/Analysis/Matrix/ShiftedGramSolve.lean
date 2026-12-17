/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Matrix.EuclideanAction
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Real linear systems with a diagonal and a Gram shift

The matrix `B + t I + u A Aᵀ` stays positive definite for nonnegative
parameters. This gives a two-way formula for solutions of the shifted
linear system, including when the Gram matrix has deficient rank.
-/

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Add a nonnegative diagonal shift and a nonnegative multiple of a Gram matrix. -/
theorem PosDef.add_scalar_gram {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (A : Matrix ι κ ℝ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (B + t • (1 : Matrix ι ι ℝ) + u • (A * Aᵀ)).PosDef := by
  have hGram : (A * Aᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose A
  exact (hB.add_posSemidef (PosSemidef.one.smul ht)).add_posSemidef (hGram.smul hu)

/-- A Euclidean linear system is equivalent to the explicit inverse formula
whenever its coefficient matrix is a unit. -/
theorem toEuclideanLin_eq_iff_eq_inv_apply {H : Matrix ι ι ℝ} (hH : IsUnit H)
    (x y : EuclideanSpace ℝ ι) :
    toEuclideanLin H x = y ↔ x = toEuclideanLin H⁻¹ y := by
  have hdet := (isUnit_iff_isUnit_det H).mp hH
  constructor
  · rintro rfl
    rw [toEuclideanLin_mul_apply, nonsing_inv_mul H hdet, toEuclideanLin, toLpLin_one]
    rfl
  · rintro rfl
    rw [toEuclideanLin_mul_apply, mul_nonsing_inv H hdet, toEuclideanLin, toLpLin_one]
    rfl

end Matrix
