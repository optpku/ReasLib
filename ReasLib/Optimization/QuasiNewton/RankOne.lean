/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.EuclideanSeminorm
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real

/-!
# A dual-norm-normalized rank-one Hessian update

The update adds a multiple of `g gᵀ` to a positive-definite matrix `G`, using
the squared dual norm of `g` to normalize the correction. For `0 < δ < 1`
the update preserves positive definiteness. The Sherman–Morrison formula
expresses its inverse as `G⁻¹` minus a rank-one correction in the direction
`G⁻¹ g`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 7.
-/

public section

noncomputable section

open scoped Matrix PositiveDefMatrixNorm

namespace Matrix

variable {n : ℕ}

/-- The relative-accuracy rank-one Hessian update adds the outer product of `g` to `G`
with coefficient `(δ / (1 - δ)) / ‖g‖[G,*]^2`, where `‖g‖[G,*]` is the dual norm
induced by the positive-definite matrix `G`. -/
@[expose] def rankOneHessianUpdate
    (δ : ℝ) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.1 + ((δ / (1 - δ)) / ‖g‖[G,*] ^ 2) • vecMulVec g.ofLp g.ofLp

/-- The updated Hessian is `G` plus the outer product of `g` scaled by the relative-accuracy
factor divided by the squared dual norm. -/
theorem rankOneHessianUpdate_def
    (δ : ℝ) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (g : EuclideanSpace ℝ (Fin n)) :
    rankOneHessianUpdate δ G g =
      G.1 + ((δ / (1 - δ)) / ‖g‖[G,*] ^ 2) • vecMulVec g.ofLp g.ofLp := rfl

private theorem rankOneHessianUpdateCoeff_nonneg
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (δ / (1 - δ)) / ‖g‖[G,*] ^ 2 :=
  div_nonneg (div_nonneg hδ.1.le (sub_nonneg.mpr hδ.2.le)) (sq_nonneg _)

private theorem rankOneHessianUpdate_dualNormSq_pos
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) : 0 < ‖g‖[G,*] ^ 2 := by
  have hg_coord : g.ofLp ≠ 0 := fun h ↦
    hg (WithLp.ofLp_injective 2 (h.trans (WithLp.ofLp_zero 2).symm))
  rw [positiveDefMatrixNorm_dualNorm_sq_eq_inner_inv, inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using G.2.inv.dotProduct_mulVec_pos hg_coord

/-- For `0 < δ < 1`, the rank-one Hessian update preserves positive definiteness by
adding a nonnegative multiple of a positive-semidefinite outer product to `G`. -/
theorem rankOneHessianUpdate_posDef
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    (rankOneHessianUpdate δ G g).PosDef := by
  rw [rankOneHessianUpdate_def]
  have hOuter : (vecMulVec g.ofLp g.ofLp).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star g.ofLp
  exact G.2.add_posSemidef (hOuter.smul (rankOneHessianUpdateCoeff_nonneg hδ G g))

/-- For `0 < δ < 1`, the Sherman–Morrison correction to `G⁻¹` subtracts the outer product
of `g` multiplied on both sides by `G⁻¹`, with coefficient `δ / ‖g‖[G,*]^2`. -/
theorem rankOneHessianUpdate_inv
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    (rankOneHessianUpdate δ G g)⁻¹ =
      G.1⁻¹ - (δ / ‖g‖[G,*] ^ 2) • (G.1⁻¹ * vecMulVec g.ofLp g.ofLp * G.1⁻¹) := by
  by_cases hg : g = 0
  · subst g
    simp [rankOneHessianUpdate_def]
  · let u := g.ofLp
    let q : ℝ := ‖g‖[G,*] ^ 2
    let c : ℝ := (δ / (1 - δ)) / q
    have hq : q ≠ 0 := ne_of_gt (rankOneHessianUpdate_dualNormSq_pos G hg)
    have hδ_ne : 1 - δ ≠ 0 := ne_of_gt (sub_pos.mpr hδ.2)
    have hq_eval : u ⬝ᵥ (G.1⁻¹ *ᵥ u) = q := by
      dsimp only [q, u]
      rw [positiveDefMatrixNorm_dualNorm_sq_eq_inner_inv, inner_toEuclideanLin_eq_dotProduct_mulVec]
    have hSchur : 1 + c * q = (1 - δ)⁻¹ := by
      dsimp only [c]
      rw [div_mul_cancel₀ _ hq, one_add_div hδ_ne, sub_add_cancel, one_div]
    have hScalar : 1 + u ⬝ᵥ (G.1⁻¹ *ᵥ (c • u)) = (1 - δ)⁻¹ := by
      rw [mulVec_smul, dotProduct_smul, hq_eval, smul_eq_mul, hSchur]
    have hCoeff : ((1 - δ)⁻¹)⁻¹ * c = δ / q := by
      dsimp only [c]
      rw [inv_inv, ← mul_div_assoc, mul_comm (1 - δ), div_mul_cancel₀ _ hδ_ne]
    rw [rankOneHessianUpdate_def]
    change (G.1 + c • vecMulVec u u)⁻¹ =
      G.1⁻¹ - (δ / q) • (G.1⁻¹ * vecMulVec u u * G.1⁻¹)
    rw [← smul_vecMulVec c u u, inv_add_vecMulVec _ _ _ G.2.isUnit
      (hScalar.trans_ne (inv_ne_zero hδ_ne)), hScalar]
    simp only [mulVec_smul, smul_vecMulVec, smul_smul, hCoeff, mul_vecMulVec, vecMulVec_mul]

/-- For `0 < δ < 1`, the dual-norm-normalized rank-one Hessian update has the
displayed outer-product expansion and its inverse has the Sherman–Morrison expansion. -/
theorem rankOneHessianUpdate_eq_and_inv
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    rankOneHessianUpdate δ G g =
      G.1 + ((δ / (1 - δ)) / ‖g‖[G,*] ^ 2) • vecMulVec g.ofLp g.ofLp ∧
    (rankOneHessianUpdate δ G g)⁻¹ =
      G.1⁻¹ - (δ / ‖g‖[G,*] ^ 2) • (G.1⁻¹ * vecMulVec g.ofLp g.ofLp * G.1⁻¹) :=
  ⟨rankOneHessianUpdate_def δ G g, rankOneHessianUpdate_inv hδ G g⟩

end Matrix
