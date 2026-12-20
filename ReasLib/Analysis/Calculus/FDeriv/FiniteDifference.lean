/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Estimates
public import ReasLib.Analysis.Calculus.FDeriv.Matrix
public import ReasLib.Analysis.Matrix.OperatorNorm
public import Mathlib.Analysis.Normed.Lp.PiLp
public import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Error bounds for forward-difference Jacobians

For a differentiable map on an open convex set with `γ`-Lipschitz
Fréchet derivative, a forward difference along a unit basis vector has
column error at most `(γ / 2) * |h|` when the step is nonzero and both
sample points lie in the set.

The column estimate gives the same bound in the induced `ℓ¹` matrix norm
for standard `ℓ¹` coordinates. For maps between Euclidean spaces of
dimension `n` on a ball, it also bounds the maximum entry and yields an
operator norm estimate with the factor `√(n * n)`.
-/

public section

universe u v

/-- Reconstructing a real coordinate vector in the standard `WithLp 1` basis
has ambient norm equal to the sum of the absolute values of its coordinates. -/
private lemma norm_piLpBasisFun_symm_eq_l1Norm {m : ℕ}
    (c : Fin m → ℝ) :
    ‖(PiLp.basisFun 1 ℝ (Fin m)).equivFun.symm c‖ = l1Norm c := by
  simpa [PiLp.basisFun_equivFun, WithLp.coe_symm_linearEquiv, l1Norm_eq_sum_abs,
    Real.norm_eq_abs] using (PiLp.norm_eq_of_L1 (WithLp.toLp 1 c))

/-- If a differentiable map has `γ`-Lipschitz Fréchet derivative on an open convex set,
the norm of its `j`-th forward-difference Jacobian error column reconstructed in the
codomain basis is at most `(γ / 2) * |h|` when `e j` is a unit vector, `h ≠ 0`,
and both the base point and the sample lie in the set. -/
theorem finiteDifferenceJacobianColumnError_le
    {n m : ℕ}
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (u : Module.Basis (Fin m) ℝ Y)
    (D : Set X)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (γ : NNReal)
    (j : Fin n)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hF : DifferentiableOn ℝ F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hunit : ‖e j‖ = 1)
    (hstep : x + h • e j ∈ D)
    (hh : h ≠ 0) :
    ‖u.equivFun.symm
        ((finiteDifferenceJacobianMatrix e u F x h - fderivMatrix e u F x).col j)‖ ≤
      ((γ : ℝ) / 2) * |h| := by
  rw [finiteDifferenceJacobianErrorColumn_eq_directional]
  exact finiteDifferenceDirectionalError_le
    e D F x h γ j hD_open hD_convex hx hF hLip hunit hstep hh

/-- For a differentiable map between real `WithLp 1` coordinate spaces with
`γ`-Lipschitz Fréchet derivative on an open convex set, the column-sum operator norm
of the forward-difference Jacobian error in the standard bases is at most
`(γ / 2) * |h|` if `h ≠ 0` and the base point and every coordinate sample lie in the set. -/
theorem l1OpNorm_finiteDifferenceJacobianError_le {n m : ℕ}
    (D : Set (WithLp 1 (Fin n → ℝ)))
    (F : WithLp 1 (Fin n → ℝ) → WithLp 1 (Fin m → ℝ))
    (x : WithLp 1 (Fin n → ℝ))
    (h : ℝ)
    (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hF : DifferentiableOn ℝ F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hstep : ∀ j : Fin n, x + h • (PiLp.basisFun 1 ℝ (Fin n)) j ∈ D)
    (hh : h ≠ 0) :
    Matrix.l1OpNorm (finiteDifferenceJacobianMatrix
        (PiLp.basisFun 1 ℝ (Fin n))
        (PiLp.basisFun 1 ℝ (Fin m))
        F x h -
      fderivMatrix
        (PiLp.basisFun 1 ℝ (Fin n))
        (PiLp.basisFun 1 ℝ (Fin m))
        F x) ≤
      ((γ : ℝ) / 2) * |h| := by
  let E :=
    finiteDifferenceJacobianMatrix (PiLp.basisFun 1 ℝ (Fin n)) (PiLp.basisFun 1 ℝ (Fin m))
        F x h -
      fderivMatrix (PiLp.basisFun 1 ℝ (Fin n)) (PiLp.basisFun 1 ℝ (Fin m)) F x
  change Matrix.l1OpNorm E ≤ _
  rw [matrixOneNorm_eq_matrixInfinityNorm_transpose]
  refine matrixInfinityNorm_le_of_rowVectorOneNorm_le E.transpose _ (by positivity) ?_
  intro j
  have hunit : ‖PiLp.basisFun 1 ℝ (Fin n) j‖ = 1 := by
    rw [PiLp.basisFun_apply, PiLp.norm_single, norm_one]
  have hcol := finiteDifferenceJacobianColumnError_le
    (PiLp.basisFun 1 ℝ (Fin n)) (PiLp.basisFun 1 ℝ (Fin m))
    D F x h γ j hD_open hD_convex hx hF hLip hunit (hstep j) hh
  rw [norm_piLpBasisFun_symm_eq_l1Norm] at hcol
  simpa only [Matrix.row_transpose] using hcol

variable {n : ℕ}

private noncomputable abbrev coordBasis :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

section

open scoped Matrix.Norms.Elementwise

/-- On a ball where the derivative is `γ`-Lipschitz, the max-entry norm of the forward
Jacobian error in standard coordinates is at most `(γ / 2) * |h|` for nonzero `h` when
the base point and all forward samples lie in the ball. -/
lemma finiteDifferenceJacobianError_maxEntryNorm_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x : EuclideanSpace ℝ (Fin n)) (r h : ℝ) (γ : NNReal)
    (hx : x ∈ Metric.ball xStar r)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hstep : ∀ j : Fin n, x + h • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ Metric.ball xStar r)
    (hh : h ≠ 0) :
    matrixMaxEntryNorm
        (finiteDifferenceJacobianMatrix
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F x h -
          fderivMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F x) ≤
      ((γ : ℝ) / 2) * |h| := by
  have hC : 0 ≤ ((γ : ℝ) / 2) * |h| := by
    positivity
  -- Reduce the max-entry norm bound to a pointwise estimate for each matrix coefficient.
  unfold matrixMaxEntryNorm
  refine (Matrix.norm_le_iff hC).2 ?_
  intro i j
  have hcol :
      ‖WithLp.toLp (2 : ENNReal)
          ((finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
              fderivMatrix coordBasis coordBasis F x).col j)‖ ≤
        ((γ : ℝ) / 2) * |h| := by
    simpa using
      (finiteDifferenceJacobianColumnError_le
        coordBasis coordBasis (Metric.ball xStar r) F x h γ j
        Metric.isOpen_ball (convex_ball xStar r) hx hF hLip (by simp) (hstep j) hh)
  have hentry :
      ‖(finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
            fderivMatrix coordBasis coordBasis F x) i j‖ ≤
        ‖WithLp.toLp (2 : ENNReal)
          ((finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
              fderivMatrix coordBasis coordBasis F x).col j)‖ := by
    -- Each entry is bounded by the Euclidean norm of its column.
    simpa using
      (PiLp.norm_apply_le
        (x := WithLp.toLp (2 : ENNReal)
          ((finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
              fderivMatrix coordBasis coordBasis F x).col j)) i)
  exact hentry.trans hcol

end

section

open scoped Matrix.Norms.L2Operator

/-- On a ball where the derivative is `γ`-Lipschitz, the Euclidean operator norm of the forward
Jacobian error is at most `√(n * n) * (γ / 2) * |h|` for nonzero `h` when the base point
and all forward samples lie in the ball. -/
lemma finiteDifferenceJacobianL2Error_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x : EuclideanSpace ℝ (Fin n)) (r h : ℝ) (γ : NNReal)
    (hx : x ∈ Metric.ball xStar r)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hstep : ∀ j : Fin n, x + h • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ Metric.ball xStar r)
    (hh : h ≠ 0) :
    ‖finiteDifferenceJacobianMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F x h -
        fderivMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F x‖ ≤
      Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |h|) := by
  -- First move from the operator norm to the max-entry norm.
  calc
    ‖finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
        fderivMatrix coordBasis coordBasis F x‖
        ≤ Real.sqrt ((n * n : ℕ) : ℝ) *
            matrixMaxEntryNorm
              (finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
                fderivMatrix coordBasis coordBasis F x) := by
          simpa using
            matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm
              (finiteDifferenceJacobianMatrix coordBasis coordBasis F x h -
                fderivMatrix coordBasis coordBasis F x)
    _ ≤ Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |h|) :=
          mul_le_mul_of_nonneg_left
            (finiteDifferenceJacobianError_maxEntryNorm_le F xStar x r h γ hx hF hLip hstep hh)
            (Real.sqrt_nonneg _)

end
