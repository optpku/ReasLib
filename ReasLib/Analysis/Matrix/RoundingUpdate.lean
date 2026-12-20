/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.EuclideanSeminorm
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-one interpolation for centrally symmetric rounding

The interpolated matrix `(1 - α) G + α ggᵀ` stays positive definite for
`0 ≤ α < 1` when `G` is positive definite. Its squared primal norm is the
same convex combination of the old squared norm and the squared inner
product with `g`. The module also evaluates the scalar correction in
the matrix determinant lemma using the inverse quadratic form of `G`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

public section

noncomputable section

open Matrix
open scoped PositiveDefMatrixNorm

variable {n : ℕ}

/-- The rank-one interpolation of `G` toward the outer product `ggᵀ` with coefficient `α`. -/
@[expose] def centralSymmetricRoundingUpdatedMatrix
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - α) • G + α • Matrix.vecMulVec g g

-- Proof sketch: unfold `centralSymmetricRoundingUpdatedMatrix`.
/-- Expanding `centralSymmetricRoundingUpdatedMatrix G g α` gives `(1 - α) G + α ggᵀ`. -/
theorem centralSymmetricRoundingUpdatedMatrix_eq
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    centralSymmetricRoundingUpdatedMatrix G g α =
      (1 - α) • G + α • Matrix.vecMulVec g g :=
  rfl

/-- At `α = 0`, the rank-one update `G(α)` is the original matrix `G`. -/
@[simp] theorem centralSymmetricRoundingUpdatedMatrix_zero
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    centralSymmetricRoundingUpdatedMatrix G g 0 = G := by
  simp [centralSymmetricRoundingUpdatedMatrix_eq]

/-- The rank-one update stays positive definite on `α ∈ [0, 1)`. -/
lemma centralSymmetricRoundingUpdatedMatrix_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (centralSymmetricRoundingUpdatedMatrix G g α).PosDef := by
  rcases hα with ⟨hα0, hα1⟩
  have hone_sub_pos : 0 < 1 - α := by
    linarith
  have hrankOne_psd : (Matrix.vecMulVec g g).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star g
  -- Add the nonnegative rank-one perturbation to the positive-definite scaled base matrix.
  rw [centralSymmetricRoundingUpdatedMatrix_eq]
  exact (hG.smul hone_sub_pos).add_posSemidef (hrankOne_psd.smul hα0)

/-- The `1 × 1` correction term in the matrix determinant lemma collapses
to the inverse quadratic form `1 + c ⟪g, G⁻¹ g⟫`. -/
lemma Matrix.det_one_add_rankOneCorrection
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (1 + Matrix.replicateRow (Fin 1) g.ofLp * G⁻¹ *
        Matrix.replicateCol (Fin 1) ((c • g).ofLp)).det =
      1 + c * inner ℝ g ((Matrix.toEuclideanLin G⁻¹) g) := by
  rw [Matrix.det_fin_one]
  have hmul :
      G⁻¹ * Matrix.replicateCol (Fin 1) ((c • g).ofLp) =
        Matrix.replicateCol (Fin 1) (((Matrix.toEuclideanLin G⁻¹) (c • g)).ofLp) := by
    ext i j
    fin_cases j
    change ((G⁻¹ *ᵥ (c • g).ofLp) i) =
      (((Matrix.toEuclideanLin G⁻¹) (c • g)).ofLp) i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  -- Move the rank-one correction to a scalar identity at the unique entry of the `1 × 1` matrix.
  calc
    (((1 : Matrix (Fin 1) (Fin 1) ℝ) +
        Matrix.replicateRow (Fin 1) g.ofLp * G⁻¹ *
          Matrix.replicateCol (Fin 1) (c • g).ofLp) 0 0)
        = (((1 : Matrix (Fin 1) (Fin 1) ℝ) +
            Matrix.replicateRow (Fin 1) g.ofLp *
              Matrix.replicateCol (Fin 1)
                (((Matrix.toEuclideanLin G⁻¹) (c • g)).ofLp)) 0 0) := by
            rw [Matrix.mul_assoc, hmul]
    _ = 1 + g.ofLp ⬝ᵥ (((Matrix.toEuclideanLin G⁻¹) (c • g)).ofLp) := by
          simp [Matrix.replicateRow_mul_replicateCol_apply]
    _ = 1 + c * inner ℝ g ((Matrix.toEuclideanLin G⁻¹) g) := by
          rw [map_smul, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul,
            Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec, Matrix.ofLp_toLpLin,
            Matrix.toLin'_apply]

/-- The action of the interpolated matrix on `x` is the same linear combination
of the base and rank-one matrix actions. -/
lemma centralSymmetricRoundingUpdatedMatrix_toEuclideanLin
    (G : Matrix (Fin n) (Fin n) ℝ) (g x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    (centralSymmetricRoundingUpdatedMatrix G g α).toEuclideanLin x =
      (1 - α) • (G.toEuclideanLin x) + α • ((Matrix.vecMulVec g g).toEuclideanLin x) := by
  -- Expand the matrix action to isolate the rank-one term.
  simp [centralSymmetricRoundingUpdatedMatrix_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The squared primal norm of the updated matrix is the convex combination
of the base quadratic form and the square of `⟪g, x⟫`. -/
lemma centralSymmetricRoundingUpdatedMatrix_primalNorm_sq
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ‖x‖[⟨centralSymmetricRoundingUpdatedMatrix G g α, centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα⟩] ^
        (2 : ℕ) =
      (1 - α) * ‖x‖[⟨G, hG⟩] ^ (2 : ℕ) + α * (inner ℝ g x) ^ (2 : ℕ) := by
  let updated : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨centralSymmetricRoundingUpdatedMatrix G g α, centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα⟩
  -- Rewrite the updated quadratic form through the linearized matrix action.
  calc
    ‖x‖[updated] ^ (2 : ℕ) = inner ℝ ((updated.1).toEuclideanLin x) x := by
      simpa [updated] using positiveDefMatrixNorm_sq_eq_inner updated x
    _ = inner ℝ
          ((1 - α) • (G.toEuclideanLin x) + α • ((Matrix.vecMulVec g g).toEuclideanLin x)) x := by
      rw [centralSymmetricRoundingUpdatedMatrix_toEuclideanLin]
    _ =
        inner ℝ ((1 - α) • (G.toEuclideanLin x)) x +
          inner ℝ (α • ((Matrix.vecMulVec g g).toEuclideanLin x)) x := by
            rw [inner_add_left]
    _ = (1 - α) * inner ℝ (G.toEuclideanLin x) x +
          α * inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin x) x := by
            simp [real_inner_smul_left]
    _ = (1 - α) * ‖x‖[⟨G, hG⟩] ^ (2 : ℕ) + α * (inner ℝ g x) ^ (2 : ℕ) := by
          rw [← positiveDefMatrixNorm_sq_eq_inner ⟨G, hG⟩ x, Matrix.vecMulVec_quadratic]

/-- The updated primal norm is bounded by the larger of the old norm and
the signed linear form. -/
lemma centralSymmetricRoundingUpdatedMatrix_primalNorm_le_max
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ‖x‖[⟨centralSymmetricRoundingUpdatedMatrix G g α, centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα⟩] ≤
      max ‖x‖[⟨G, hG⟩] |inner ℝ g x| := by
  let updated : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨centralSymmetricRoundingUpdatedMatrix G g α, centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα⟩
  let m : ℝ := max ‖x‖[⟨G, hG⟩] |inner ℝ g x|
  have hα_nonneg : 0 ≤ α := hα.1
  have hone_sub_nonneg : 0 ≤ 1 - α := by
    linarith [hα.2]
  have hnorm_nonneg : 0 ≤ ‖x‖[⟨G, hG⟩] := by
    positivity
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]
    exact le_trans hnorm_nonneg (le_max_left _ _)
  have hsq_base : ‖x‖[⟨G, hG⟩] ^ (2 : ℕ) ≤ m ^ (2 : ℕ) := by
    rw [sq_le_sq]
    simp [m, abs_of_nonneg hnorm_nonneg, abs_of_nonneg hm_nonneg]
  have hsq_inner : (inner ℝ g x) ^ (2 : ℕ) ≤ m ^ (2 : ℕ) := by
    rw [sq_le_sq]
    simp [m, abs_of_nonneg hm_nonneg]
  have hsq :
      ‖x‖[updated] ^ (2 : ℕ) ≤ m ^ (2 : ℕ) := by
    calc
      ‖x‖[updated] ^ (2 : ℕ)
          = (1 - α) * ‖x‖[⟨G, hG⟩] ^ (2 : ℕ) + α * (inner ℝ g x) ^ (2 : ℕ) := by
              simpa [updated] using centralSymmetricRoundingUpdatedMatrix_primalNorm_sq G hG g x hα
      _ ≤ (1 - α) * m ^ (2 : ℕ) + α * m ^ (2 : ℕ) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hsq_base hone_sub_nonneg)
              (mul_le_mul_of_nonneg_left hsq_inner hα_nonneg)
      _ = m ^ (2 : ℕ) := by
            ring
  -- Compare squares in the nonnegative regime and then drop the squares.
  exact le_of_sq_le_sq hsq hm_nonneg

end
