/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.EuclideanSeminorm
public import Mathlib.Data.Matrix.Mul
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Star.Real

/-!
# The one-sided rounding matrix update

The one-sided rounding update adds a multiple of the outer product `ggᵀ` to
`(1 - α) G` for a positive-definite matrix `G`. The coefficient depends on the
step `α` and the dual norm of `g` induced by `G`. The associated quadratic form
is a sum of a scaled squared matrix norm and a multiple of the squared inner
product with `g`. For `0 ≤ α < 1` the updated matrix is positive definite,
including at zero dual radius, where the rank-one term vanishes.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

public section

noncomputable section

open scoped PositiveDefMatrixNorm

variable {n : ℕ}

/-- For a positive-definite matrix `G` on `ℝⁿ`, the one-sided rounding update along `g`
with parameter `α` is `(1 - α) G + (α / r + ((r - 1) / 2)^2 (α / r)^2) ggᵀ`, where
`r = ‖g‖[G,*]` is the dual norm induced by `G`. The update is defined for every `g` and
`α`. Conditions such as `α ∈ [0, 1]` and nonvanishing of the radius belong to later
containment and determinant-ratio estimates. -/
@[expose] def oneSidedRoundingUpdatedMatrix
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let r := ‖g‖[G,*]
  (1 - α) • G.1 +
    ((α / r) + (((r - 1) / 2) ^ (2 : ℕ)) * (α / r) ^ (2 : ℕ)) •
      Matrix.vecMulVec g g

/-- The one-sided rounding update is the sum of the rescaled matrix `(1 - α) G`
and the outer-product term whose coefficient is expressed in the dual norm of `g`. -/
theorem oneSidedRoundingUpdatedMatrix_def
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    oneSidedRoundingUpdatedMatrix G g α =
      (1 - α) • G.1 +
        ((α / ‖g‖[G,*]) +
            (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) •
          Matrix.vecMulVec g g :=
  rfl

variable {n : ℕ}

/-- The one-sided update preserves positive definiteness for steps in `[0, 1)` at nonzero dual
radius. -/
lemma oneSidedRoundingUpdatedMatrix_posDef
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (oneSidedRoundingUpdatedMatrix G g α).PosDef := by
  rcases hα with ⟨hα0, hα1⟩
  have hr_nonneg : 0 ≤ ‖g‖[G,*] := by
    rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
    exact Real.sqrt_nonneg _
  have hr_pos : 0 < ‖g‖[G,*] := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
  have hone_sub_pos : 0 < 1 - α := by
    linarith
  have hcoeff_nonneg :
      0 ≤ (α / ‖g‖[G,*]) +
        (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ) := by
    -- Each summand in the rank-one coefficient is nonnegative on `[0, 1)`.
    have hdiv_nonneg : 0 ≤ α / ‖g‖[G,*] := div_nonneg hα0 hr_pos.le
    have hsquare_nonneg :
        0 ≤ (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ) := by
      positivity
    linarith
  -- Add the nonnegative rank-one term to the positive-definite scaled base matrix.
  rw [oneSidedRoundingUpdatedMatrix_def]
  exact (G.2.smul hone_sub_pos).add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star g).smul hcoeff_nonneg)

/-- The quadratic form of the update is the scaled base norm squared plus the rank-one coefficient
times the squared pairing with `g`. -/
lemma oneSidedRoundingUpdatedMatrix_quadratic
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    inner ℝ ((Matrix.toEuclideanLin (oneSidedRoundingUpdatedMatrix G g α)) x) x =
      (1 - α) * ‖x‖[G] ^ (2 : ℕ) +
        ((α / ‖g‖[G,*]) +
            (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) *
          (inner ℝ g x) ^ (2 : ℕ) :=
  by
  -- Expand the updated matrix action into the scaled base term and the rank-one correction.
  calc
    inner ℝ ((Matrix.toEuclideanLin (oneSidedRoundingUpdatedMatrix G g α)) x) x
      = inner ℝ
          ((1 - α) • ((Matrix.toEuclideanLin G.1) x) +
            ((α / ‖g‖[G,*]) +
                (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) •
              ((Matrix.vecMulVec g g).toEuclideanLin x)) x := by
          simp [oneSidedRoundingUpdatedMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ =
        inner ℝ ((1 - α) • ((Matrix.toEuclideanLin G.1) x)) x +
          inner ℝ
            (((α / ‖g‖[G,*]) +
                  (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) •
                ((Matrix.vecMulVec g g).toEuclideanLin x)) x := by
          rw [inner_add_left]
    _ =
        (1 - α) * inner ℝ ((Matrix.toEuclideanLin G.1) x) x +
          ((α / ‖g‖[G,*]) +
              (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) *
            inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin x) x := by
          simp [real_inner_smul_left]
    _ =
        (1 - α) * ‖x‖[G] ^ (2 : ℕ) +
          ((α / ‖g‖[G,*]) +
              (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) *
            (inner ℝ g x) ^ (2 : ℕ) := by
          rw [← positiveDefMatrixNorm_sq_eq_inner G x, Matrix.vecMulVec_quadratic]

/-- For steps in `[0, 1)` the update is positive definite, including at zero dual radius when it is
a positive rescaling. -/
lemma oneSidedRoundingUpdatedMatrix_posDef_of_mem_Ico
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (oneSidedRoundingUpdatedMatrix G g α).PosDef :=
  by
  by_cases hzero : ‖g‖[G,*] = 0
  · rcases hα with ⟨_, hα1⟩
    have hone_sub_pos : 0 < 1 - α := by
      linarith
    have hmatrix :
        oneSidedRoundingUpdatedMatrix G g α = (1 - α) • G.1 := by
      -- On the zero-radius branch, every `α / ‖g‖[G,*]` term vanishes definitionally.
      simp [oneSidedRoundingUpdatedMatrix_def, hzero]
    rw [hmatrix]
    exact G.2.smul hone_sub_pos
  · -- Away from the degenerate branch, reuse the nonzero-radius positive-definiteness theorem.
    exact oneSidedRoundingUpdatedMatrix_posDef G g hzero hα
