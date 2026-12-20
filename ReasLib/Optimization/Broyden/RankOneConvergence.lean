/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Matrix
public import ReasLib.Optimization.Broyden.RankOneIteration
public import ReasLib.Optimization.QuasiNewton.SmallStart
import ReasLib.Analysis.Convergence.RRate
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.FrobeniusRankOne
import ReasLib.Analysis.Matrix.OperatorNorm
import ReasLib.Analysis.Normed.Operator.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Local convergence of rank-one Broyden iteration

For a system of nonlinear equations, sufficiently small errors in the starting
point and its initial Jacobian approximation give a well-defined rank-one Broyden
iteration under the local quasi-Newton assumptions. An operator-norm bound on the
update controls the Jacobian error on a Lyapunov domain and gives linear convergence.
Square summability of the secant error ratios then gives Q-superlinear convergence
to the selected zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open Filter
open scoped BigOperators Matrix

namespace Broyden.RankOne

variable {n : ℕ}

section

open scoped Matrix.Norms.L2Operator

/-- Evaluating the Euclidean continuous linear operator of a matrix agrees with its linear action. -/
private lemma matrixToOperator_apply
    (M : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) M z = Matrix.toEuclideanLin M z := by
  exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ T z)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M)

/-- Transport from matrices to Euclidean operators preserves the operator norm of a difference. -/
private lemma matrixToOperator_sub_norm_eq
    (M N : Matrix (Fin n) (Fin n) ℝ) :
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) M -
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) N‖ = ‖M - N‖ := by
  simpa only [map_sub] using Matrix.l2_opNorm_toEuclideanCLM (M - N)

/-- A generated Broyden matrix run inherits well-definedness and linear convergence from a
small-start Jacobian run with the same initial data. -/
private lemma wellDefinedAndLinear_of_smallStartConvergence
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hsmall :
      JacobianQuasiNewtonSmallStartConvergence D F domU
        (Broyden.RankOne.updateFunction F) hF.xStar x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (hgen : Broyden.RankOne.IsGeneratedIteration F x0 B0 x B) :
    Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B ∧
      LinearlyConvergesTo x hF.xStar := by
  rcases hsmall.exists_iteration with ⟨A, hlinearA⟩
  have hmatch := hgen.eq_jacobianIteration A
  have hwell :
      Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B := by
    -- Transport domain membership and invertibility from the abstract Jacobian run.
    refine hgen.toWellDefined ?_ ?_
    · intro k
      simpa [(hmatch k).1] using A.iterates_mem k
    · intro k
      simpa [(hmatch k).2] using A.matrices_invertible k
  have hlinear :
      LinearlyConvergesTo x hF.xStar := by
    -- The geometric convergence rate is invariant under the stagewise identification `x = A.x`.
    rcases hlinearA with ⟨C, q, hC, hq, hbound⟩
    refine ⟨C, q, hC, hq, ?_⟩
    intro k
    simpa [(hmatch k).1] using hbound k
  exact ⟨hwell, hlinear⟩

/-- The normalized rank-one correction `(sᵀ s)⁻¹ u sᵀ` has Euclidean
operator norm at most `‖u‖ / ‖s‖`. -/
private lemma normalizedRankOneCorrection_opNorm_le
    (u s : EuclideanSpace ℝ (Fin n)) :
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ((((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec u s : Matrix (Fin n) (Fin n) ℝ))‖ ≤
      ‖u‖ / ‖s‖ := by
  let M : Matrix (Fin n) (Fin n) ℝ := (dotProduct s s)⁻¹ • Matrix.vecMulVec u s
  have hmap : M.toEuclideanLin.toContinuousLinearMap =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) M :=
    ContinuousLinearMap.ext fun z ↦ (matrixToOperator_apply M z).symm
  have hnorm := Matrix.toEuclideanLin_opNorm_le_frobenius_norm M
  rw [hmap] at hnorm
  exact hnorm.trans (Matrix.frobenius_norm_normalized_vecMulVec_le u s)

/-- A well-defined, linearly convergent Broyden run with a vanishing secant-error ratio
converges Q-superlinearly. -/
private lemma qSuperlinear_of_wellDefinedLinearAndSecantErrorRatio
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hwell : Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B)
    (hlinear : LinearlyConvergesTo x hF.xStar)
    (hsecant :
      Tendsto
        (quasiNewtonSecantErrorRatio F hF.xStar (fun k ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)) x)
        atTop
        (nhds 0)) :
    HasQSuperlinearConvergenceTo x hF.xStar := by
  have hx_tendsto :
      Tendsto x atTop (nhds hF.xStar) :=
    (linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear).1
  have hstep :
      ∀ k : ℕ,
        x (k + 1) = x k - ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)).inverse (F (x k)) := by
    intro k
    simpa [Broyden.RankOne.nextIterate, quasiNewtonNextIterate] using hwell.generated.step_eq k
  exact
    (quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero F hF
      (fun k ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)) x hwell.matrices_invertible hstep hwell.iterates_mem
      hx_tendsto).2 hsecant

/-- Sufficiently small operator-norm perturbations of the derivative at the selected zero remain invertible. -/
private lemma isInvertible_near_fderiv
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ρ > 0, ∀ ⦃B : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))⦄,
      ‖B - fderiv ℝ F hF.xStar‖ < ρ → B.IsInvertible := by
  let DFstar : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fderiv ℝ F hF.xStar
  have hRange :
      Set.range (fun e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) ↦ (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∈
        nhds DFstar := by
    -- Rewrite the reference Jacobian as a continuous linear equivalence and use its standard
    -- neighborhood inside the ambient operator space.
    rcases hF.fderiv_isInvertible with ⟨e, he⟩
    simpa [DFstar, he] using e.nhds
  rcases Metric.mem_nhds_iff.mp hRange with ⟨ρ, hρ_pos, hρsub⟩
  refine ⟨ρ, hρ_pos, ?_⟩
  intro B hB
  have hBall : B ∈ Metric.ball DFstar ρ := by
    simpa [Metric.mem_ball, dist_eq_norm, DFstar] using hB
  rcases hρsub hBall with ⟨e, he⟩
  -- Membership in the nearby equivalence range witnesses invertibility.
  simpa [he] using (ContinuousLinearMap.isInvertible_equiv (f := e))

/-- Broyden states whose iterate belongs to `D` and lies within distance `ε` of `xStar`,
with operator error relative to `DFstar` plus `6 * γ` times the iterate error at most `2 * δ`. -/
@[expose] def lyapunovDom
    (D : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (γ ε δ : ℝ) : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
  {p |
    p.1 ∈ D ∧
      ‖p.1 - xStar‖ ≤ ε ∧
        ‖p.2 - DFstar‖ + 6 * γ * ‖p.1 - xStar‖ ≤ 2 * δ}

/-- A state belongs to the Broyden Lyapunov domain exactly when its point belongs to `D`
and satisfies the iterate-radius and combined operator-error bounds. -/
theorem mem_lyapunovDom_iff
    {D : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {γ ε δ : ℝ} {p : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} :
    p ∈ lyapunovDom D xStar DFstar γ ε δ ↔
      p.1 ∈ D ∧ ‖p.1 - xStar‖ ≤ ε ∧
        ‖p.2 - DFstar‖ + 6 * γ * ‖p.1 - xStar‖ ≤ 2 * δ :=
  Iff.rfl

/-- Uniform bounds on the derivative error and inverse norm imply a one-step contraction
by one half when their combined coefficient is at most one half. -/
private lemma halfCurrentNextError_of_uniformBounds
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ξ ε δ : ℝ}
    (hx : x ∈ D)
    (hB : B.IsInvertible)
    (hinv : ‖B.inverse‖ ≤ ξ)
    (hBclose : ‖B - fderiv ℝ F hF.xStar‖ ≤ 2 * δ)
    (hxerr : ‖x - hF.xStar‖ ≤ ε)
    (hcontract : ξ * (max hF.gamma 0 * ε + 2 * δ) ≤ 1 / 2) :
    ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤ (1 / 2 : ℝ) * ‖x - hF.xStar‖ := by
  have hξ_nonneg : 0 ≤ ξ := le_trans (norm_nonneg _) hinv
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (B - fderiv ℝ F hF.xStar), hBclose]
  have hγ_nonneg : 0 ≤ max hF.gamma 0 := by
    simp
  have hinner :
      (max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) * ‖x - hF.xStar‖ ≤
        (max hF.gamma 0 * ε + 2 * δ) * ‖x - hF.xStar‖ := by
    have hcoeff :
        max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖ ≤
          max hF.gamma 0 * ε + 2 * δ := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  calc
    ‖quasiNewtonNextIterate F x B - hF.xStar‖
        ≤ ‖B.inverse‖ *
            ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) *
              ‖x - hF.xStar‖) := QuasiNewton.nextError_le hF hx hB
    _ ≤ ξ * ((max hF.gamma 0 * ε + 2 * δ) * ‖x - hF.xStar‖) := by
          exact mul_le_mul hinv hinner (by positivity) hξ_nonneg
    _ = (ξ * (max hF.gamma 0 * ε + 2 * δ)) * ‖x - hF.xStar‖ := by
          ring
    _ ≤ (1 / 2 : ℝ) * ‖x - hF.xStar‖ := by
          exact mul_le_mul_of_nonneg_right hcontract (norm_nonneg _)

/-- For a Broyden step in `D`, the matrix operator error grows by at most the nonnegative
radial derivative bound times the sum of the next iterate error and twice the current iterate error. -/
private lemma update_matrixError_le
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {B Bnext : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D)
    (hxnext : quasiNewtonNextIterate F x B ∈ D)
    (hBnext : Bnext ∈ Broyden.RankOne.updateFunction F x B) :
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm Bnext - EuclideanSpace.fderivMatrix F hF.xStar‖ ≤
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - EuclideanSpace.fderivMatrix F hF.xStar‖ +
        max hF.gamma 0 *
          (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖) := by
  let xNext : EuclideanSpace ℝ (Fin n) := quasiNewtonNextIterate F x B
  let s : EuclideanSpace ℝ (Fin n) := xNext - x
  let y : EuclideanSpace ℝ (Fin n) := F xNext - F x
  let DF : Matrix (Fin n) (Fin n) ℝ := EuclideanSpace.fderivMatrix F hF.xStar
  let correction : Matrix (Fin n) (Fin n) ℝ :=
    (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin DF s) s
  have hupdate :
      Bnext =
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (broydenRankOneUpdate ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B) s y) := by
    simpa [xNext, s, y] using
      (Broyden.RankOne.mem_updateFunction_iff F x B Bnext).1 hBnext
  have hrem :
      ‖y - Matrix.toEuclideanLin DF s‖ ≤
        max hF.gamma 0 *
          (‖xNext - hF.xStar‖ + 2 * ‖x - hF.xStar‖) * ‖s‖ := by
    have hDFapply :
        Matrix.toEuclideanLin DF s = (fderiv ℝ F hF.xStar) s := by
      simpa [DF, EuclideanSpace.fderivMatrix, s] using
        (matrixToOperator_apply (EuclideanSpace.fderivMatrix F hF.xStar) s).symm
    -- Rewrite the linearization remainder exactly on the Broyden secant step `s = xNext - x`.
    simpa [xNext, s, y, DF, hDFapply] using
      linearizationRemainder_le_errorControl F hF hxnext hx
  have hcorr :
      ‖correction‖ ≤
        max hF.gamma 0 *
          (‖xNext - hF.xStar‖ + 2 * ‖x - hF.xStar‖) := by
    have hrank :
        ‖correction‖ ≤ ‖y - Matrix.toEuclideanLin DF s‖ / ‖s‖ := by
      have hrankOp :
          ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) correction‖ ≤ ‖y - Matrix.toEuclideanLin DF s‖ / ‖s‖ := by
        simpa [correction] using
          normalizedRankOneCorrection_opNorm_le
            (y - Matrix.toEuclideanLin DF s) s
      have hcorrNorm : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) correction‖ = ‖correction‖ := by
        exact Matrix.l2_opNorm_toEuclideanCLM correction
      rw [hcorrNorm] at hrankOp
      exact hrankOp
    by_cases hs : s = 0
    · have hzero :
        y - Matrix.toEuclideanLin DF s = 0 := by
          have : ‖y - Matrix.toEuclideanLin DF s‖ ≤ 0 := by
            simpa [hs] using hrem
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
      -- On a zero step, the rank-one correction collapses because its numerator is zero.
      have hnonneg :
          0 ≤
            max hF.gamma 0 *
              (‖xNext - hF.xStar‖ + 2 * ‖x - hF.xStar‖) := by
        positivity
      simpa [correction, hs, hzero] using hnonneg
    · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      refine hrank.trans ?_
      refine (div_le_iff₀ hs_pos).2 ?_
      simpa using hrem
  -- Decompose the update as the projector term plus the normalized correction and bound each
  -- contribution separately.
  calc
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm Bnext - EuclideanSpace.fderivMatrix F hF.xStar‖
        = ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - DF) *
              ((1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) +
            correction‖ := by
              rw [hupdate, StarAlgEquiv.symm_apply_apply]
              simpa [DF, correction] using
                congrArg norm
                  (update_sub_eq (EuclideanSpace.fderivMatrix F hF.xStar) ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B) s y)
    _ ≤
        ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - DF) *
            ((1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)‖ +
          ‖correction‖ := norm_add_le _ _
    _ ≤
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - DF‖ *
            ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s‖ +
          ‖correction‖ := by
            exact add_le_add (norm_mul_le _ _) le_rfl
    _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - DF‖ * 1 + ‖correction‖ := by
          gcongr
          exact Matrix.l2_opNorm_rankOneProjectorComplement_le_one s
    _ = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - EuclideanSpace.fderivMatrix F hF.xStar‖ + ‖correction‖ := by
          simp [DF]
    _ ≤
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - EuclideanSpace.fderivMatrix F hF.xStar‖ +
          max hF.gamma 0 *
            (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖) := by
              gcongr

/-- When the current and next points lie in `D`, the Broyden update increases the operator
error by at most `max hF.gamma 0` times the sum of the next iterate error and twice the current iterate error. -/
theorem update_opNorm_error_le
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {B Bnext : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D)
    (hxnext : quasiNewtonNextIterate F x B ∈ D)
    (hBnext : Bnext ∈ Broyden.RankOne.updateFunction F x B) :
    ‖Bnext - fderiv ℝ F hF.xStar‖ ≤
      ‖B - fderiv ℝ F hF.xStar‖ +
        max hF.gamma 0 *
          (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖) := by
  have hnextEq :
      ‖Bnext - fderiv ℝ F hF.xStar‖ =
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm Bnext - EuclideanSpace.fderivMatrix F hF.xStar‖ := by
    simpa [EuclideanSpace.fderivMatrix] using
      (matrixToOperator_sub_norm_eq
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm Bnext) (EuclideanSpace.fderivMatrix F hF.xStar))
  have hcurrEq :
      ‖B - fderiv ℝ F hF.xStar‖ =
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - EuclideanSpace.fderivMatrix F hF.xStar‖ := by
    simpa [EuclideanSpace.fderivMatrix] using
      (matrixToOperator_sub_norm_eq
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B) (EuclideanSpace.fderivMatrix F hF.xStar))
  -- Rewrite both operator-norm errors on the matrix surface exactly once.
  calc
    ‖Bnext - fderiv ℝ F hF.xStar‖
        = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm Bnext - EuclideanSpace.fderivMatrix F hF.xStar‖ := hnextEq
    _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B - EuclideanSpace.fderivMatrix F hF.xStar‖ +
          max hF.gamma 0 *
            (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖) :=
          update_matrixError_le hF hx hxnext hBnext
    _ = ‖B - fderiv ℝ F hF.xStar‖ +
          max hF.gamma 0 *
            (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖) := by
          rw [← hcurrEq]

/-- Suitable positive Lyapunov radii give invertible states, invariance under the
Broyden update, and a one-step contraction by one half. -/
private lemma lyapunovSupport_of_smallRadii
    (D : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ε > 0, ∃ δ > 0,
      SupportsLocalWellDefinedJacobianIteration
        (Broyden.RankOne.updateFunction F) F hF.xStar (fderiv ℝ F hF.xStar)
        (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) ε δ) := by
  let γF0 : ℝ := max hF.gamma 0
  have hγF0_nonneg : 0 ≤ γF0 := by
    simp [γF0]
  have hDnhds : D ∈ nhds hF.xStar := hF.open_domain.mem_nhds hF.xStar_mem
  rcases Metric.mem_nhds_iff.mp hDnhds with ⟨ρD, hρD_pos, hball⟩
  rcases isInvertible_near_fderiv hF with ⟨ρInv, hρInv_pos, hInvNear⟩
  rcases hF.fderiv_isInvertible.exists_norm_inverse_le with
    ⟨ρNorm, hρNorm_pos, ξ, hξ_pos, hInverseBound⟩
  let ρ : ℝ := min ρInv ρNorm
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hρInv_pos hρNorm_pos
  have hρ_le_inv : ρ ≤ ρInv := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρ_le_norm : ρ ≤ ρNorm := by
    dsimp [ρ]
    exact min_le_right _ _
  let δ : ℝ := min (ρ / 4) (1 / (8 * ξ))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min ?_ ?_
    · nlinarith
    · positivity
  have hδ_le_rho_quarter : δ ≤ ρ / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (8 * ξ) := by
    dsimp [δ]
    exact min_le_right _ _
  have hδ_lt_ρ : δ < ρ := by
    have hquarter_lt : ρ / 4 < ρ := by
      nlinarith
    exact lt_of_le_of_lt hδ_le_rho_quarter hquarter_lt
  have h2δ_lt_ρ : 2 * δ < ρ := by
    nlinarith
  let ε : ℝ := min (ρD / 2) (min (δ / (6 * γF0 + 1)) (1 / (4 * ξ * (γF0 + 1))))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min ?_ ?_
    · nlinarith
    · refine lt_min ?_ ?_
      · positivity
      · positivity
  have hε_le_rhoD_half : ε ≤ ρD / 2 := by
    dsimp [ε]
    exact min_le_left _ _
  have hε_lt_ρD : ε < ρD := by
    have hhalf_lt : ρD / 2 < ρD := by
      nlinarith
    exact lt_of_le_of_lt hε_le_rhoD_half hhalf_lt
  have hε_le_δratio : ε ≤ δ / (6 * γF0 + 1) := by
    dsimp [ε]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_inv : ε ≤ 1 / (4 * ξ * (γF0 + 1)) := by
    dsimp [ε]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hγF0_add_one_pos : 0 < γF0 + 1 := by
    nlinarith
  have h6γF0ε : 6 * γF0 * ε ≤ δ := by
    have hden_pos : 0 < 6 * γF0 + 1 := by
      nlinarith
    have htmp : ε * (6 * γF0 + 1) ≤ δ := by
      exact (le_div_iff₀ hden_pos).mp hε_le_δratio
    nlinarith
  have hγpart :
      ξ * (γF0 * ε) ≤ 1 / 4 := by
    have hγF0ε :
        γF0 * ε ≤ (γF0 + 1) * ε := by
      nlinarith
    have hmain :
        (γF0 + 1) * ε ≤ (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) := by
      exact mul_le_mul_of_nonneg_left hε_le_inv (by nlinarith)
    have hrewrite :
        (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) = 1 / (4 * ξ) := by
      field_simp [hξ_pos.ne', hγF0_add_one_pos.ne']
    have htmp : γF0 * ε ≤ 1 / (4 * ξ) := by
      exact hγF0ε.trans (hmain.trans_eq hrewrite)
    have hmul : ξ * (γF0 * ε) ≤ ξ * (1 / (4 * ξ)) := by
      exact mul_le_mul_of_nonneg_left htmp (le_of_lt hξ_pos)
    have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
      field_simp [hξ_pos.ne']
    exact hmul.trans_eq hξrewrite
  have hδpart : ξ * (2 * δ) ≤ 1 / 4 := by
    have htwoδ :
        2 * δ ≤ 2 * (1 / (8 * ξ)) := by
      exact mul_le_mul_of_nonneg_left hδ_le_inv (by positivity)
    have htwoδ' : 2 * δ ≤ 1 / (4 * ξ) := by
      have hrewrite : 2 * (1 / (8 * ξ)) = 1 / (4 * ξ) := by
        field_simp [hξ_pos.ne']
        ring
      exact htwoδ.trans_eq hrewrite
    have hmul : ξ * (2 * δ) ≤ ξ * (1 / (4 * ξ)) := by
      exact mul_le_mul_of_nonneg_left htwoδ' (le_of_lt hξ_pos)
    have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
      field_simp [hξ_pos.ne']
    exact hmul.trans_eq hξrewrite
  have hcontract : ξ * (γF0 * ε + 2 * δ) ≤ 1 / 2 := by
    nlinarith [hγpart, hδpart]
  refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
    intro x B hx hB
    have hxD : x ∈ D := by
      apply hball
      simpa [Metric.mem_ball, dist_eq_norm] using lt_trans hx hε_lt_ρD
    have hdom :
        ‖B - fderiv ℝ F hF.xStar‖ + 6 * γF0 * ‖x - hF.xStar‖ ≤ 2 * δ := by
      nlinarith [le_of_lt hB, le_of_lt hx, h6γF0ε]
    have hBinv :
        B.IsInvertible := by
      apply hInvNear
      exact lt_of_lt_of_le (lt_trans hB hδ_lt_ρ) hρ_le_inv
    exact ⟨⟨hxD, le_of_lt hx, hdom⟩, hBinv⟩
  · refine ⟨?_, ?_⟩
    · intro x B _ _
      -- The Broyden rank-one rule is singleton-valued, so every admissible stage has an update.
      refine ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (broydenRankOneUpdate ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B)
          (quasiNewtonNextIterate F x B - x)
          (F (quasiNewtonNextIterate F x B) - F x)), ?_⟩
      simp [Broyden.RankOne.updateFunction]
    · intro x B Bnext hdom hBinv hBnext
      rcases hdom with ⟨hxD, hxε, hlyap⟩
      have hBclose : ‖B - fderiv ℝ F hF.xStar‖ ≤ 2 * δ := by
        nlinarith [hlyap, norm_nonneg (x - hF.xStar), hγF0_nonneg]
      have hBltNorm : ‖B - fderiv ℝ F hF.xStar‖ < ρNorm := by
        exact lt_of_lt_of_le (lt_of_le_of_lt hBclose h2δ_lt_ρ) hρ_le_norm
      have hInvBound : ‖B.inverse‖ ≤ ξ := hInverseBound hBltNorm
      have hnext_half :
          ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤ (1 / 2 : ℝ) * ‖x - hF.xStar‖ :=
        halfCurrentNextError_of_uniformBounds hF hxD hBinv hInvBound hBclose hxε hcontract
      have hxnext_le_ε : ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤ ε := by
        calc
          ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤ (1 / 2 : ℝ) * ‖x - hF.xStar‖ := hnext_half
          _ ≤ ‖x - hF.xStar‖ := by
                have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
                have hnorm_nonneg : 0 ≤ ‖x - hF.xStar‖ := norm_nonneg (x - hF.xStar)
                simpa using mul_le_mul_of_nonneg_right hhalf_le_one hnorm_nonneg
          _ ≤ ε := hxε
      have hxnextD : quasiNewtonNextIterate F x B ∈ D := by
        apply hball
        have hxnext_lt_ρD : ‖quasiNewtonNextIterate F x B - hF.xStar‖ < ρD := by
          exact lt_of_le_of_lt hxnext_le_ε hε_lt_ρD
        simpa [Metric.mem_ball, dist_eq_norm] using hxnext_lt_ρD
      have hBnext_raw :=
        update_opNorm_error_le hF hxD hxnextD hBnext
      have hnextLyap :
          ‖Bnext - fderiv ℝ F hF.xStar‖ +
              6 * γF0 * ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤
            2 * δ := by
        set t : ℝ :=
          γF0 * (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖)
        set s : ℝ := 6 * γF0 * ‖quasiNewtonNextIterate F x B - hF.xStar‖
        have hscalar :
            t + s ≤ 6 * γF0 * ‖x - hF.xStar‖ := by
          have hinner :
              ‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖ +
                  6 * ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤
                6 * ‖x - hF.xStar‖ := by
            nlinarith [hnext_half, norm_nonneg (x - hF.xStar)]
          have hscaled := mul_le_mul_of_nonneg_left hinner hγF0_nonneg
          calc
            t + s
                = γF0 *
                    (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖ +
                      6 * ‖quasiNewtonNextIterate F x B - hF.xStar‖) := by
                        simp [t, s]
                        ring
            _ ≤ γF0 * (6 * ‖x - hF.xStar‖) := hscaled
            _ = 6 * γF0 * ‖x - hF.xStar‖ := by ring
        have hBnext_sum :
            ‖Bnext - fderiv ℝ F hF.xStar‖ + s ≤
              ‖B - fderiv ℝ F hF.xStar‖ + (t + s) := by
          have hraw :
              ‖Bnext - fderiv ℝ F hF.xStar‖ + s ≤
                ‖B - fderiv ℝ F hF.xStar‖ + t + s :=
            add_le_add_left hBnext_raw s
          calc
            ‖Bnext - fderiv ℝ F hF.xStar‖ + s
                ≤ ‖B - fderiv ℝ F hF.xStar‖ + t + s := hraw
            _ = ‖B - fderiv ℝ F hF.xStar‖ + (t + s) := by ring
        calc
          ‖Bnext - fderiv ℝ F hF.xStar‖ + s
              ≤ ‖B - fderiv ℝ F hF.xStar‖ + (t + s) := hBnext_sum
          _ ≤ ‖B - fderiv ℝ F hF.xStar‖ + 6 * γF0 * ‖x - hF.xStar‖ := by
                have hraw :
                    ‖B - fderiv ℝ F hF.xStar‖ + (t + s) ≤
                      ‖B - fderiv ℝ F hF.xStar‖ + 6 * γF0 * ‖x - hF.xStar‖ :=
                  add_le_add_right hscalar ‖B - fderiv ℝ F hF.xStar‖
                exact hraw
          _ ≤ 2 * δ := hlyap
      have hnextTerm_nonneg :
          0 ≤ 6 * γF0 * ‖quasiNewtonNextIterate F x B - hF.xStar‖ := by
        positivity
      have hBnextClose : ‖Bnext - fderiv ℝ F hF.xStar‖ ≤ 2 * δ := by
        have hdrop :
            ‖Bnext - fderiv ℝ F hF.xStar‖ ≤
              ‖Bnext - fderiv ℝ F hF.xStar‖ +
                6 * γF0 * ‖quasiNewtonNextIterate F x B - hF.xStar‖ :=
          le_add_of_nonneg_right hnextTerm_nonneg
        exact hdrop.trans hnextLyap
      have hBnextInv :
          Bnext.IsInvertible := by
        apply hInvNear
        exact lt_of_lt_of_le (lt_of_le_of_lt hBnextClose h2δ_lt_ρ) hρ_le_inv
      have hnextDom :
          (quasiNewtonNextIterate F x B, Bnext) ∈
            lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) ε δ := by
        refine ⟨hxnextD, hxnext_le_ε, ?_⟩
        simpa [γF0] using hnextLyap
      exact ⟨hBnextInv, hnextDom⟩

/-- On a Lyapunov domain with suitable positive radii, the Broyden update satisfies the additive
local update bound with parameter `4 * max hF.gamma 0`. -/
private lemma lyapunovAdditiveUpdateCondition
    (D : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ε > 0, ∃ δ > 0,
      SatisfiesAdditiveLocalUpdateBound
        (Broyden.RankOne.updateFunction F) F hF.xStar (fderiv ℝ F hF.xStar)
        (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) ε δ)
        (4 * max hF.gamma 0) := by
  rcases lyapunovSupport_of_smallRadii D F hF with ⟨ε, hε, δ, hδ, hSupport⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  refine ⟨hSupport, ?_⟩
  intro x B Bnext hdom hBinv hBnext
  have hAdvance := hSupport.2.2 x B Bnext hdom hBinv hBnext
  rcases hdom with ⟨hxD, _, _⟩
  rcases hAdvance with ⟨_, hnextDom⟩
  have hxnextD : quasiNewtonNextIterate F x B ∈ D := hnextDom.1
  set a : ℝ := ‖quasiNewtonNextIterate F x B - hF.xStar‖
  set b : ℝ := ‖x - hF.xStar‖
  have ha : 0 ≤ a := by
    simp [a]
  have hb : 0 ≤ b := by
    simp [b]
  have hγ_nonneg : 0 ≤ max hF.gamma 0 := by
    simp
  have hscalar :
      max hF.gamma 0 * (a + 2 * b) ≤
        ((4 * max hF.gamma 0) / 2) * (a + b) := by
    nlinarith
  -- Reuse the operator-surface additive estimate and then widen the scalar coefficient once.
  calc
    ‖Bnext - fderiv ℝ F hF.xStar‖
        ≤ ‖B - fderiv ℝ F hF.xStar‖ +
            max hF.gamma 0 *
              (‖quasiNewtonNextIterate F x B - hF.xStar‖ + 2 * ‖x - hF.xStar‖) :=
      update_opNorm_error_le hF hxD hxnextD hBnext
    _ = ‖B - fderiv ℝ F hF.xStar‖ + max hF.gamma 0 * (a + 2 * b) := by
          simp [a, b]
    _ ≤ ‖B - fderiv ℝ F hF.xStar‖ + ((4 * max hF.gamma 0) / 2) * (a + b) := by
          simpa [add_assoc, add_left_comm, add_comm] using
            add_le_add_left hscalar ‖B - fderiv ℝ F hF.xStar‖
    _ = ‖B - fderiv ℝ F hF.xStar‖ +
          ((4 * max hF.gamma 0) / 2) *
            (‖quasiNewtonNextIterate F x B - hF.xStar‖ + ‖x - hF.xStar‖) := by
          simp [a, b]

/-- Under the local quasi-Newton assumptions, sufficiently small initial iterate and matrix
operator errors yield a well-defined, linearly convergent Broyden run on a Lyapunov domain. -/
theorem smallStartConvergence
    (D : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ εDom > 0, ∃ δDom > 0, ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ B0 : Matrix (Fin n) (Fin n) ℝ,
      ‖x0 - hF.xStar‖ < ε →
      ‖B0 - EuclideanSpace.fderivMatrix F hF.xStar‖ < δ →
        JacobianQuasiNewtonSmallStartConvergence D F
          (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
          (Broyden.RankOne.updateFunction F) hF.xStar x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0) := by
  rcases lyapunovAdditiveUpdateCondition D F hF with
    ⟨εDom, hεDom, δDom, hδDom, hUpdate⟩
  rcases
      QuasiNewton.smallStartConvergence_of_update_bound D F hF
        (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
        (Broyden.RankOne.updateFunction F)
        (Or.inl ⟨4 * max hF.gamma 0, hUpdate⟩) with
    ⟨ε, hε, δ, hδ, hsmall⟩
  refine ⟨εDom, hεDom, δDom, hδDom, ε, hε, δ, hδ, ?_⟩
  intro x0 B0 hx0 hB0
  have hB0op :
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0 - fderiv ℝ F hF.xStar‖ < δ := by
    have hnormEq :
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0 - fderiv ℝ F hF.xStar‖ =
          ‖B0 - EuclideanSpace.fderivMatrix F hF.xStar‖ := by
      simpa [EuclideanSpace.fderivMatrix] using
        (matrixToOperator_sub_norm_eq B0 (EuclideanSpace.fderivMatrix F hF.xStar))
    rw [hnormEq]
    exact hB0
  simpa using hsmall x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0) hx0 hB0op

/-- For `0 ≤ b ≤ a`, the square root of `a² - b²` is at most `a - b² / (2 * a)`,
with total division at `a = 0`. -/
private lemma sqrt_sq_sub_sq_le
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    Real.sqrt (a ^ 2 - b ^ 2) ≤ a - b ^ 2 / (2 * a) := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      nlinarith
    subst ha0
    subst hb0
    simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hright_nonneg : 0 ≤ a - b ^ 2 / (2 * a) := by
      have hdiv : b ^ 2 / (2 * a) ≤ a / 2 := by
        have htwoa_pos : 0 < 2 * a := by positivity
        refine (div_le_iff₀ htwoa_pos).2 ?_
        nlinarith
      nlinarith
    refine Real.sqrt_le_iff.mpr ?_
    constructor
    · exact hright_nonneg
    · have hsq :
          a ^ 2 - b ^ 2 ≤ (a - b ^ 2 / (2 * a)) ^ 2 := by
        -- After clearing the positive denominator, the desired bound is the elementary
        -- quadratic identity.
        field_simp [ha0]
        nlinarith
      simpa using hsq

/-- Lyapunov-domain membership bounds the Frobenius error of the Jacobian matrix
by `√n * (2 * δDom)`. -/
private lemma frobeniusError_uniformBound
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0)) :
    ∀ k,
      matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) ≤
        Real.sqrt (n : ℝ) * (2 * δDom) := by
  intro k
  rcases A.in_dom k with ⟨_, _, hlyap⟩
  have hγ_nonneg : 0 ≤ max hF.gamma 0 := by
    simp
  have hop :
      ‖A.B k - fderiv ℝ F hF.xStar‖ ≤ 2 * δDom := by
    -- Drop the nonnegative Lyapunov correction term to isolate the operator-norm error.
    nlinarith [hlyap, norm_nonneg (A.x k - hF.xStar), hγ_nonneg]
  have hmatrix :
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar‖ ≤ 2 * δDom := by
    have hEq :
        ‖A.B k - fderiv ℝ F hF.xStar‖ =
          ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar‖ := by
      simpa [EuclideanSpace.fderivMatrix] using
        matrixToOperator_sub_norm_eq
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k)) (EuclideanSpace.fderivMatrix F hF.xStar)
    rw [hEq] at hop
    exact hop
  -- Compare the Frobenius norm to the matrix `ℓ₂` operator norm once.
  calc
    matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar)
        ≤ Real.sqrt (n : ℝ) *
            ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar‖ :=
          matrixFrobeniusNorm_le_sqrt_cols_mul_matrixL2OperatorNorm _
    _ ≤ Real.sqrt (n : ℝ) * (2 * δDom) := by
          gcongr

end

section

open scoped Matrix.Norms.Frobenius

/-- The secant-error ratio of a Jacobian-side Broyden run equals the norm of the matrix
error applied to the step, divided by the step norm. -/
private lemma secantRatio_eq_matrixRatio
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (k : ℕ) :
    quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k =
      ‖Matrix.toEuclideanLin
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar)
          (A.x (k + 1) - A.x k)‖ / ‖A.x (k + 1) - A.x k‖ := by
  -- Rewrite the operator difference through `Matrix.toEuclideanCLM.symm` once, then stay on the matrix side.
  rw [quasiNewtonSecantErrorRatio_apply]
  have hdiff :
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) =
        A.B k - fderiv ℝ F hF.xStar := by
    calc
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar)
          =
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k)) -
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (EuclideanSpace.fderivMatrix F hF.xStar) := by
                simp
      _ = A.B k - fderiv ℝ F hF.xStar := by
            simp [EuclideanSpace.fderivMatrix]
  rw [← hdiff, matrixToOperator_apply]

/-- The secant-error ratio is bounded by the Frobenius norm of the matrix error. -/
private lemma secantRatio_le_frobeniusError
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (k : ℕ) :
    quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k ≤
      matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) := by
  by_cases hstep : A.x (k + 1) = A.x k
  · -- A zero step makes the secant quotient vanish outright.
    rw [secantRatio_eq_matrixRatio hF A k]
    have hnonneg : 0 ≤ matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) := by
      exact norm_nonneg _
    simp [hstep, hnonneg]
  · have hstepPos : 0 < ‖A.x (k + 1) - A.x k‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hstep)
    -- Otherwise divide the matrix-vector Frobenius estimate by the positive step norm.
    rw [secantRatio_eq_matrixRatio hF A k]
    refine (div_le_iff₀ hstepPos).2 ?_
    simpa [Matrix.toLpLin_apply (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.sub_mulVec,
      l2Norm, lpNorm, mul_comm] using
      (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar)
        (A.x (k + 1) - A.x k).ofLp)

/-- The next Jacobian matrix error is the projected current error plus the normalized
outer product of the nonlinear secant residual and the step. -/
private lemma frobeniusOneStepDecomposition
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (k : ℕ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar =
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) *
          ((1 : Matrix (Fin n) (Fin n) ℝ) -
            (dotProduct (A.x (k + 1) - A.x k) (A.x (k + 1) - A.x k))⁻¹ •
              Matrix.vecMulVec (A.x (k + 1) - A.x k) (A.x (k + 1) - A.x k)) +
        (dotProduct (A.x (k + 1) - A.x k) (A.x (k + 1) - A.x k))⁻¹ •
          Matrix.vecMulVec
            (F (A.x (k + 1)) - F (A.x k) -
              Matrix.toEuclideanLin (EuclideanSpace.fderivMatrix F hF.xStar) (A.x (k + 1) - A.x k))
            (A.x (k + 1) - A.x k) := by
  -- Unpack the singleton Broyden update rule and then invoke the exact matrix decomposition.
  have hupdate :
      A.B (k + 1) =
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (broydenRankOneUpdate
            ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k))
            (A.x (k + 1) - A.x k)
            (F (A.x (k + 1)) - F (A.x k))) := by
    have hmem :=
      (Broyden.RankOne.mem_updateFunction_iff F (A.x k) (A.B k) (A.B (k + 1))).1
        (A.update_mem k)
    simpa [A.step_eq k] using hmem
  rw [hupdate, StarAlgEquiv.symm_apply_apply]
  simpa using
    update_sub_eq
      (EuclideanSpace.fderivMatrix F hF.xStar) ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k)) (A.x (k + 1) - A.x k)
      (F (A.x (k + 1)) - F (A.x k))

/-- The Frobenius error grows by at most the nonlinear remainder bound on one Broyden step. -/
private lemma frobeniusOneStepUpperBound
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (k : ℕ) :
    matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar) ≤
      matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) +
        max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖) := by
  let E : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar
  let ENext : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar
  let s : EuclideanSpace ℝ (Fin n) := A.x (k + 1) - A.x k
  let P : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s
  let u : EuclideanSpace ℝ (Fin n) :=
    F (A.x (k + 1)) - F (A.x k) - Matrix.toEuclideanLin (EuclideanSpace.fderivMatrix F hF.xStar) s
  let corr : Matrix (Fin n) (Fin n) ℝ :=
    ((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec u s
  let rem : ℝ := max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)
  have hdecomp : ENext = E * P + corr := by
    simpa [E, ENext, s, P, u, corr] using frobeniusOneStepDecomposition hF A k
  have hremVec :
      ‖u‖ ≤ rem * ‖s‖ := by
    have hDFapply :
        Matrix.toEuclideanLin (EuclideanSpace.fderivMatrix F hF.xStar) s = (fderiv ℝ F hF.xStar) s := by
      simpa [EuclideanSpace.fderivMatrix, s] using
        (matrixToOperator_apply (EuclideanSpace.fderivMatrix F hF.xStar) s).symm
    -- Rewrite the linearization remainder exactly on the Broyden secant step.
    simpa [u, rem, s, hDFapply] using
      linearizationRemainder_le_errorControl F hF (A.iterates_mem (k + 1)) (A.iterates_mem k)
  have hcorr :
      matrixFrobeniusNorm corr ≤ rem := by
    by_cases hs : s = 0
    · have hrem_nonneg : 0 ≤ rem := by
        positivity
      have hcorr_zero : matrixFrobeniusNorm corr = 0 := by
        simp [corr, s, hs]
      rw [hcorr_zero]
      exact hrem_nonneg
    · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      -- Divide the normalized rank-one Frobenius estimate by the positive step norm.
      refine (Matrix.frobenius_norm_normalized_vecMulVec_le u s).trans ?_
      refine (div_le_iff₀ hs_pos).2 ?_
      simpa [rem] using hremVec
  have hproj_le :
      matrixFrobeniusNorm (E * P) ≤ matrixFrobeniusNorm E := by
    have hsq :
        (matrixFrobeniusNorm (E * P)) ^ 2 ≤ (matrixFrobeniusNorm E) ^ 2 := by
      calc
        (matrixFrobeniusNorm (E * P)) ^ 2 = (matrixFrobeniusNorm E) ^ 2 - (‖Matrix.toEuclideanLin E s‖ / ‖s‖) ^ 2 := by
          simpa [E, P, s] using Matrix.frobenius_norm_mul_rankOneProjectorComplement_sq E s
        _ ≤ (matrixFrobeniusNorm E) ^ 2 := by
            nlinarith [sq_nonneg (‖Matrix.toEuclideanLin E s‖ / ‖s‖)]
    have hleft_nonneg : 0 ≤ matrixFrobeniusNorm (E * P) := by
      exact norm_nonneg _
    have hright_nonneg : 0 ≤ matrixFrobeniusNorm E := by
      exact norm_nonneg _
    exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsq
  have htriangle :
      matrixFrobeniusNorm (E * P + corr) ≤ matrixFrobeniusNorm (E * P) + matrixFrobeniusNorm corr := by
    simpa using (norm_add_le (E * P) corr)
  -- Bound the next Frobenius error by the projector contribution and the remainder term.
  calc
    matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar) = matrixFrobeniusNorm ENext := by
      rfl
    _ = matrixFrobeniusNorm (E * P + corr) := by
          exact congrArg matrixFrobeniusNorm hdecomp
    _ ≤ matrixFrobeniusNorm (E * P) + matrixFrobeniusNorm corr := htriangle
    _ ≤ matrixFrobeniusNorm E + rem := by
          gcongr
    _ = matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) +
          max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖) := by
          rfl

/-- The squared secant-error ratio is bounded by twice the current Frobenius error
times the drop in Frobenius error plus the nonlinear remainder within that factor. -/
private lemma frobeniusOneStepRecurrence
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (k : ℕ) :
    (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2 ≤
      2 * matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) *
        ((matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) -
            matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar)) +
          max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)) := by
  let E : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar
  let ENext : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar
  let s : EuclideanSpace ℝ (Fin n) := A.x (k + 1) - A.x k
  let P : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s
  let u : EuclideanSpace ℝ (Fin n) :=
    F (A.x (k + 1)) - F (A.x k) - Matrix.toEuclideanLin (EuclideanSpace.fderivMatrix F hF.xStar) s
  let corr : Matrix (Fin n) (Fin n) ℝ :=
    ((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec u s
  let a : ℝ := matrixFrobeniusNorm E
  let aNext : ℝ := matrixFrobeniusNorm ENext
  let r : ℝ := quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k
  let rem : ℝ := max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)
  have hdecomp : ENext = E * P + corr := by
    simpa [E, ENext, s, P, u, corr] using frobeniusOneStepDecomposition hF A k
  have hratioEq : r = ‖Matrix.toEuclideanLin E s‖ / ‖s‖ := by
    simpa [r, E, s] using secantRatio_eq_matrixRatio hF A k
  have ha_nonneg : 0 ≤ a := by
    exact norm_nonneg _
  have hr_nonneg : 0 ≤ r := by
    rw [hratioEq]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr_le : r ≤ a := by
    simpa [r, a, E] using secantRatio_le_frobeniusError hF A k
  have hremVec :
      ‖u‖ ≤ rem * ‖s‖ := by
    have hDFapply :
        Matrix.toEuclideanLin (EuclideanSpace.fderivMatrix F hF.xStar) s = (fderiv ℝ F hF.xStar) s := by
      simpa [EuclideanSpace.fderivMatrix, s] using
        (matrixToOperator_apply (EuclideanSpace.fderivMatrix F hF.xStar) s).symm
    -- Rewrite the nonlinear remainder exactly on the secant step `s = x_{k+1} - x_k`.
    simpa [u, rem, s, hDFapply] using
      linearizationRemainder_le_errorControl F hF (A.iterates_mem (k + 1)) (A.iterates_mem k)
  have hcorr :
      matrixFrobeniusNorm corr ≤ rem := by
    by_cases hs : s = 0
    · -- On a zero step, the normalized rank-one correction vanishes because its right factor is
      -- the zero vector.
      have hrem_nonneg : 0 ≤ rem := by
        positivity
      have hcorr_zero : matrixFrobeniusNorm corr = 0 := by
        simp [corr, s, hs]
      rw [hcorr_zero]
      exact hrem_nonneg
    · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      -- Otherwise divide the normalized rank-one Frobenius bound by the positive step norm.
      refine (Matrix.frobenius_norm_normalized_vecMulVec_le u s).trans ?_
      refine (div_le_iff₀ hs_pos).2 ?_
      simpa [rem] using hremVec
  have hprojSq :
      (matrixFrobeniusNorm (E * P)) ^ 2 = a ^ 2 - r ^ 2 := by
    calc
      (matrixFrobeniusNorm (E * P)) ^ 2 = (matrixFrobeniusNorm E) ^ 2 - (‖Matrix.toEuclideanLin E s‖ / ‖s‖) ^ 2 := by
        simpa [E, P, s] using Matrix.frobenius_norm_mul_rankOneProjectorComplement_sq E s
      _ = a ^ 2 - r ^ 2 := by
        rw [show matrixFrobeniusNorm E = a by rfl, ← hratioEq]
  have hprojEq :
      matrixFrobeniusNorm (E * P) = Real.sqrt (a ^ 2 - r ^ 2) := by
    have hproj_nonneg : 0 ≤ matrixFrobeniusNorm (E * P) := by
      exact norm_nonneg _
    calc
      (matrixFrobeniusNorm (E * P)) = Real.sqrt ((matrixFrobeniusNorm (E * P)) ^ 2) := by
        simp
      _ = Real.sqrt (a ^ 2 - r ^ 2) := by rw [hprojSq]
  have hnext_le :
      aNext ≤ Real.sqrt (a ^ 2 - r ^ 2) + rem := by
    -- Bound the next Frobenius error by the projector contribution plus the normalized
    -- correction term.
    calc
      aNext = matrixFrobeniusNorm ENext := by rfl
      _ = matrixFrobeniusNorm (E * P + corr) := by
            exact congrArg matrixFrobeniusNorm hdecomp
      _ ≤ matrixFrobeniusNorm (E * P) + matrixFrobeniusNorm corr := by
            simpa using (norm_add_le (E * P) corr)
      _ ≤ matrixFrobeniusNorm (E * P) + rem := by
            gcongr
      _ = Real.sqrt (a ^ 2 - r ^ 2) + rem := by rw [hprojEq]
  have hsqrt_le :
      Real.sqrt (a ^ 2 - r ^ 2) ≤ a - r ^ 2 / (2 * a) := by
    exact sqrt_sq_sub_sq_le ha_nonneg hr_nonneg hr_le
  have hlinearized :
      aNext ≤ a - r ^ 2 / (2 * a) + rem := by
    calc
      aNext ≤ Real.sqrt (a ^ 2 - r ^ 2) + rem := hnext_le
      _ ≤ (a - r ^ 2 / (2 * a)) + rem := by
            gcongr
  by_cases ha0 : a = 0
  · have hr0 : r = 0 := by
      exact (le_antisymm hr_nonneg (by simpa [ha0] using hr_le)).symm
    change r ^ 2 ≤ 2 * a * ((a - aNext) + rem)
    rw [hr0, ha0]
    simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
    have hdiv :
        r ^ 2 / (2 * a) ≤ (a - aNext) + rem := by
      linarith
    have hmul :
        r ^ 2 ≤ ((a - aNext) + rem) * (2 * a) := by
      exact (div_le_iff₀ (show 0 < 2 * a by positivity)).mp hdiv
    change r ^ 2 ≤ 2 * a * ((a - aNext) + rem)
    nlinarith [hmul]

/-- The squared secant-error ratio is bounded by the remaining drop in Frobenius error
plus the forcing remainder, scaled by twice a fixed uniform error bound. -/
private lemma secantSq_le_telescopeTerm
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (k : ℕ) :
    (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2 ≤
      2 * (max 1 (Real.sqrt (n : ℝ) * (2 * δDom))) *
        ((matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar) -
            matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar)) +
          max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)) := by
  let a : ℝ := matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar)
  let aNext : ℝ := matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B (k + 1)) - EuclideanSpace.fderivMatrix F hF.xStar)
  let rem : ℝ := max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)
  let M : ℝ := max 1 (Real.sqrt (n : ℝ) * (2 * δDom))
  have hrec :
      (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2 ≤
        2 * a * ((a - aNext) + rem) := by
    simpa [a, aNext, rem] using frobeniusOneStepRecurrence hF A k
  have ha_le_M : a ≤ M := by
    -- Reuse the Lyapunov-domain Frobenius bound, then dominate it by the fixed majorant `M`.
    calc
      a ≤ Real.sqrt (n : ℝ) * (2 * δDom) := by
            simpa [a] using frobeniusError_uniformBound hF A k
      _ ≤ M := le_max_right _ _
  have hgap_nonneg :
      0 ≤ (a - aNext) + rem := by
    have hupper : aNext ≤ a + rem := by
      simpa [a, aNext, rem] using frobeniusOneStepUpperBound hF A k
    nlinarith
  have hmajor :
      2 * a * ((a - aNext) + rem) ≤ 2 * M * ((a - aNext) + rem) := by
    gcongr
  exact
    (hrec.trans <| by
      simpa [a, aNext, rem, M] using hmajor)

/-- The forcing remainder sequence is summable along a linearly convergent Broyden run. -/
private lemma remainder_summable_of_linearConvergence
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (hlinearA : LinearlyConvergesTo A.x hF.xStar) :
    Summable
      (fun k ↦ max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)) := by
  rcases linearlyConvergesTo_tendsto_and_summableErrorNorm hlinearA with ⟨_, herrorSum⟩
  have herrorShift : Summable (fun k ↦ ‖A.x (k + 1) - hF.xStar‖) := by
    have hshift0 : Summable (fun k ↦ ‖A.x (Nat.succ k) - hF.xStar‖) :=
      herrorSum.comp_injective Nat.succ_injective
    simpa [Nat.succ_eq_add_one] using hshift0
  have hdouble : Summable (fun k ↦ (2 : ℝ) * ‖A.x k - hF.xStar‖) := herrorSum.mul_left 2
  have hadd :
      Summable (fun k ↦ ‖A.x (k + 1) - hF.xStar‖ + (2 : ℝ) * ‖A.x k - hF.xStar‖) :=
    herrorShift.add hdouble
  simpa using hadd.mul_left (max hF.gamma 0)

/-- The squared secant-error ratios are summable along a linearly convergent Jacobian-side
Broyden iteration on the specified Lyapunov domain. -/
theorem secantErrorRatio_sqSummable
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (A : JacobianQuasiNewtonIteration D F
      (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (hlinearA : LinearlyConvergesTo A.x hF.xStar) :
    Summable (fun k ↦ (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2) := by
  let a : ℕ → ℝ := fun k ↦ matrixFrobeniusNorm ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (A.B k) - EuclideanSpace.fderivMatrix F hF.xStar)
  let rem : ℕ → ℝ :=
    fun k ↦ max hF.gamma 0 * (‖A.x (k + 1) - hF.xStar‖ + 2 * ‖A.x k - hF.xStar‖)
  let M : ℝ := max 1 (Real.sqrt (n : ℝ) * (2 * δDom))
  have ha_nonneg : ∀ k, 0 ≤ a k := by
    intro k
    exact norm_nonneg _
  have hrem_nonneg : ∀ k, 0 ≤ rem k := by
    intro k
    positivity
  have hremSum : Summable rem := by
    simpa [rem] using remainder_summable_of_linearConvergence hF A hlinearA
  -- Sum the pointwise telescope inequality, telescope the adjacent differences, and absorb the
  -- forcing partial sums into the convergent `tsum`.
  refine summable_of_sum_range_le (c := 2 * M * (a 0 + ∑' i : ℕ, rem i)) (fun k ↦ sq_nonneg _) ?_
  intro N
  calc
    ∑ i ∈ Finset.range N, (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x i) ^ 2
        ≤
          ∑ i ∈ Finset.range N,
            2 * M * (((a i - a (i + 1)) + rem i)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              simpa [a, rem, M] using secantSq_le_telescopeTerm hF A i
    _ = 2 * M * ∑ i ∈ Finset.range N, ((a i - a (i + 1)) + rem i) := by
          rw [← Finset.mul_sum]
    _ = 2 * M * ((∑ i ∈ Finset.range N, (a i - a (i + 1))) + ∑ i ∈ Finset.range N, rem i) := by
          rw [Finset.sum_add_distrib]
    _ = 2 * M * ((a 0 - a N) + ∑ i ∈ Finset.range N, rem i) := by
          rw [Finset.sum_range_sub']
    _ ≤ 2 * M * (a 0 + ∑ i ∈ Finset.range N, rem i) := by
          gcongr
          have hAN_nonneg : 0 ≤ a N := ha_nonneg N
          nlinarith
    _ ≤ 2 * M * (a 0 + ∑' i : ℕ, rem i) := by
          gcongr
          exact Summable.sum_le_tsum _ (fun i _ ↦ hrem_nonneg i) hremSum

/-- The secant-error ratio tends to zero along a generated Broyden run that agrees
with a small-start Jacobian run on the Lyapunov domain. -/
private lemma secantErrorRatio_tendsto_zero
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {εDom δDom : ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hsmall :
      JacobianQuasiNewtonSmallStartConvergence D F
        (lyapunovDom D hF.xStar (fderiv ℝ F hF.xStar) (max hF.gamma 0) εDom δDom)
        (Broyden.RankOne.updateFunction F) hF.xStar x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))
    (hgen : Broyden.RankOne.IsGeneratedIteration F x0 B0 x B)
    :
    Tendsto
      (quasiNewtonSecantErrorRatio F hF.xStar (fun k ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)) x)
      atTop
      (nhds 0) := by
  rcases hsmall.exists_iteration with ⟨A, hlinearA⟩
  have hsummable :
      Summable (fun k ↦ (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2) :=
    secantErrorRatio_sqSummable hF A hlinearA
  have hsq_tendsto :
      Tendsto
        (fun k ↦ (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2)
        atTop
        (nhds 0) := by
    exact Summable.tendsto_atTop_zero hsummable
  have hratioA_nonneg :
      ∀ k, 0 ≤ quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k := by
    intro k
    rw [quasiNewtonSecantErrorRatio_apply]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hratioA :
      Tendsto (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x) atTop (nhds 0) := by
    have hsqrt_tendsto :
        Tendsto
          (fun k ↦ Real.sqrt ((quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k) ^ 2))
          atTop
          (nhds (Real.sqrt 0)) := by
      exact (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_tendsto
    simpa [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg, hratioA_nonneg] using hsqrt_tendsto
  have hmatch := hgen.eq_jacobianIteration A
  have hEq :
      quasiNewtonSecantErrorRatio F hF.xStar (fun k ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)) x =
        quasiNewtonSecantErrorRatio F hF.xStar A.B A.x := by
    funext k
    rcases hmatch k with ⟨hxk, hBk⟩
    rcases hmatch (k + 1) with ⟨hxnext, _⟩
    simp [quasiNewtonSecantErrorRatio_apply, hxk, hxnext, hBk]
  simpa [hEq] using hratioA

end

section

open scoped Matrix.Norms.L2Operator

/-- Under the local quasi-Newton assumptions at a zero of `F`, there are positive radii for
the initial point error and the initial Jacobian matrix error in the induced ℓ₂ operator norm.
Every rank-one Broyden iteration started within these radii is well-defined and its points
converge Q-superlinearly to the selected zero. -/
theorem qSuperlinearConvergence_of_smallStart
    (D : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ B0 : Matrix (Fin n) (Fin n) ℝ,
      ‖x0 - hF.xStar‖ < ε →
      ‖B0 - EuclideanSpace.fderivMatrix F hF.xStar‖ < δ →
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n), ∀ B : ℕ → Matrix (Fin n) (Fin n) ℝ,
        Broyden.RankOne.IsGeneratedIteration F x0 B0 x B →
          Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B ∧
            HasQSuperlinearConvergenceTo x hF.xStar := by
  rcases smallStartConvergence D F hF with
    ⟨εDom, hεDom, δDom, hδDom, ε, hε, δ, hδ, hsmall⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 B0 hx0 hB0 x B hgen
  have hsmall0 := hsmall x0 B0 hx0 hB0
  rcases
      wellDefinedAndLinear_of_smallStartConvergence hF hsmall0 hgen with
    ⟨hwell, hlinear⟩
  have hsecant :
      Tendsto
        (quasiNewtonSecantErrorRatio F hF.xStar (fun k ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)) x)
        atTop
        (nhds 0) :=
    secantErrorRatio_tendsto_zero
      (εDom := εDom) (δDom := δDom) hF hsmall0 hgen
  exact
    ⟨hwell, qSuperlinear_of_wellDefinedLinearAndSecantErrorRatio hF hwell hlinear hsecant⟩

end

end Broyden.RankOne
