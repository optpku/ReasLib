/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Optimization.Algorithms.Newton.FiniteDifference
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import ReasLib.Analysis.Calculus.FDeriv.FiniteDifference
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.NeumannSeries
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local convergence of forward finite-difference Newton iteration

Near a root with invertible derivative and a local Lipschitz bound on the
derivative, sufficiently small nonzero sampling steps keep the forward
Jacobian invertible and give a linearly convergent Newton run. The one-step
error bound has a quadratic term in the current error and a term proportional
to the product of that error and the sampling step magnitude. The rate is
superlinear when the sampling steps tend to zero, and quadratic when their
magnitudes are bounded by a fixed multiple of the error or residual norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 3
-/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace FiniteDifferenceNewton

variable {n : ℕ}

private noncomputable abbrev coordBasis :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- A forward finite-difference Newton run is well defined on `D` and converges
linearly to `xStar`. It converges superlinearly if the signed steps tend to zero
and quadratically if the step magnitudes are bounded by a positive multiple of
either the error norms or the residual norms at every stage. -/
structure LocalConvergence
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n))) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hSeq : ℕ → ℝ)
    (x0 xStar : EuclideanSpace ℝ (Fin n)) : Prop where
  wellDefinedOn : WellDefinedOn F D x hSeq x0
  linear : HasLinearConvergenceTo x xStar
  superlinear_of_step_tendsto_zero :
    Tendsto hSeq atTop (𝓝 0) → HasSuperlinearConvergenceTo x xStar
  quadratic_of_step_or_residual_control :
    ((∃ c1 > 0, ∀ k : ℕ, |hSeq k| ≤ c1 * ‖x k - xStar‖) ∨
      ∃ c2 > 0, ∀ k : ℕ, |hSeq k| ≤ c2 * ‖F (x k)‖) →
    HasQuadraticConvergenceTo x xStar

/-- A well-defined, linearly convergent run has the local convergence guarantees
if it is superlinear for signed steps tending to zero and quadratic under
each of the two uniform step bounds by the error or residual norms. -/
def LocalConvergence.ofSeparateControls
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 xStar : EuclideanSpace ℝ (Fin n)}
    (hWellDefined : WellDefinedOn F D x hSeq x0)
    (hLinear : HasLinearConvergenceTo x xStar)
    (hSuperlinear : Tendsto hSeq atTop (𝓝 0) → HasSuperlinearConvergenceTo x xStar)
    (hError : (∃ c1 > 0, ∀ k : ℕ, |hSeq k| ≤ c1 * ‖x k - xStar‖) →
      HasQuadraticConvergenceTo x xStar)
    (hResidual : (∃ c2 > 0, ∀ k : ℕ, |hSeq k| ≤ c2 * ‖F (x k)‖) →
      HasQuadraticConvergenceTo x xStar) :
    LocalConvergence F D x hSeq x0 xStar where
  wellDefinedOn := hWellDefined
  linear := hLinear
  superlinear_of_step_tendsto_zero := hSuperlinear
  quadratic_of_step_or_residual_control := fun h ↦ h.elim hError hResidual

/-- The run converges quadratically if at every stage the absolute step is bounded by
a fixed positive multiple of the residual norm. -/
theorem LocalConvergence.quadratic_of_residual
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : LocalConvergence F D x hSeq x0 xStar)
    (hres : ∃ c2 > 0, ∀ k : ℕ, |hSeq k| ≤ c2 * ‖F (x k)‖) :
    HasQuadraticConvergenceTo x xStar :=
  hconv.quadratic_of_step_or_residual_control <| Or.inr hres

/-- The run converges superlinearly when the signed steps tend to zero. -/
theorem LocalConvergence.superlinear_of_steps_tendsto_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : LocalConvergence F D x hSeq x0 xStar)
    (hsteps : Tendsto hSeq atTop (𝓝 0)) :
    HasSuperlinearConvergenceTo x xStar :=
  hconv.superlinear_of_step_tendsto_zero hsteps

/-- The run converges quadratically if at every stage the absolute step is bounded by
a fixed positive multiple of the norm error. -/
theorem LocalConvergence.quadratic_of_step_control
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ}
    {x0 xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : LocalConvergence F D x hSeq x0 xStar)
    (hstep : ∃ c1 > 0, ∀ k : ℕ, |hSeq k| ≤ c1 * ‖x k - xStar‖) :
    HasQuadraticConvergenceTo x xStar :=
  hconv.quadratic_of_step_or_residual_control <| Or.inl hstep

/-- Transporting the inverse derivative into standard matrix coordinates preserves its
Euclidean operator-norm bound. -/
private lemma rootInverseCandidate_l2Norm_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (h_inverse_bound : ‖(fderiv ℝ F xStar).inverse‖ ≤ β) :
    let rootInverseCandidate :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm ((fderiv ℝ F xStar).inverse)
    ‖rootInverseCandidate‖ ≤ β := by
  dsimp only
  rw [← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]
  exact h_inverse_bound

/-- An invertible Fréchet derivative gives a unit whose value is the derivative matrix
in the standard Euclidean basis. -/
private lemma fderivMatrix_eq_unit_val
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (h_invertible : (fderiv ℝ F xStar).IsInvertible) :
    ∃ uStar : (Matrix (Fin n) (Fin n) ℝ)ˣ,
      (↑uStar : Matrix (Fin n) (Fin n) ℝ) =
        fderivMatrix coordBasis coordBasis F xStar := by
  obtain ⟨Aroot, hAroot⟩ := h_invertible
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  refine ⟨Units.map e.symm.toMonoidHom Aroot.toUnit, ?_⟩
  change e.symm (Aroot : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = _
  rw [hAroot, ← EuclideanSpace.toEuclideanCLM_fderivMatrix_stdBasis F xStar]
  exact e.symm_apply_apply _

/-- For an invertible derivative, its standard-coordinate matrix is a unit and its inverse
has the same operator-norm bound as the inverse derivative. -/
private lemma fderivMatrix_isUnit_and_inv_l2_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (h_invertible : (fderiv ℝ F xStar).IsInvertible)
    (h_inverse_bound : ‖(fderiv ℝ F xStar).inverse‖ ≤ β) :
    IsUnit (fderivMatrix coordBasis coordBasis F xStar) ∧
      ‖(fderivMatrix coordBasis coordBasis F xStar)⁻¹‖ ≤ β := by
  obtain ⟨u, hu⟩ := fderivMatrix_eq_unit_val F xStar h_invertible
  refine ⟨⟨u, hu⟩, ?_⟩
  obtain ⟨Aroot, hAroot⟩ := h_invertible
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  have hunit : u = Units.map e.symm.toMonoidHom Aroot.toUnit := by
    apply Units.ext
    change (↑u : Matrix (Fin n) (Fin n) ℝ) =
      e.symm (Aroot : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    rw [hu, hAroot, ← EuclideanSpace.toEuclideanCLM_fderivMatrix_stdBasis F xStar]
    exact (e.symm_apply_apply _).symm
  rw [← hu, ← Matrix.coe_units_inv, hunit]
  change ‖e.symm (Aroot.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ β
  have hInv :
      (fderiv ℝ F xStar).inverse =
        (Aroot.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [← hAroot, ContinuousLinearMap.inverse_equiv]
  rw [← hInv]
  exact rootInverseCandidate_l2Norm_le F xStar β h_inverse_bound

/-- The forward Jacobian differs from the root Jacobian by at most the sum of the
Lipschitz derivative drift and the forward-difference error. -/
private lemma finiteDifferenceJacobian_sub_root_l2_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x : EuclideanSpace ℝ (Fin n)) (r hk : ℝ) (γ : NNReal)
    (hr : 0 < r)
    (hx : x ∈ Metric.ball xStar r)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hstep : ∀ j : Fin n, x + hk • coordBasis j ∈ Metric.ball xStar r)
    (hhk : hk ≠ 0) :
    ‖finiteDifferenceJacobianMatrix coordBasis coordBasis F x hk -
        fderivMatrix coordBasis coordBasis F xStar‖ ≤
      (γ : ℝ) * ‖x - xStar‖ +
        Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) := by
  let Afd := finiteDifferenceJacobianMatrix coordBasis coordBasis F x hk
  let Jx := fderivMatrix coordBasis coordBasis F x
  let Jstar := fderivMatrix coordBasis coordBasis F xStar
  have hxStar : xStar ∈ Metric.ball xStar r := by
    simpa [Metric.mem_ball] using hr
  have hfd :
      ‖Afd - Jx‖ ≤
        Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) := by
    -- This is the forward-difference operator-norm estimate at the current iterate.
    simpa [Afd, Jx] using
      finiteDifferenceJacobianL2Error_le F xStar x r hk γ hx hF hLip hstep hhk
  have hroot :
      ‖Jx - Jstar‖ ≤ (γ : ℝ) * ‖x - xStar‖ := by
    -- Transport the Jacobian matrices to `fderiv` once and use the Lipschitz hypothesis there.
    calc
      ‖Jx - Jstar‖
          = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Jx - Jstar)‖ := by
              symm
              simpa using Matrix.l2_opNorm_toEuclideanCLM (Jx - Jstar)
      _ = ‖fderiv ℝ F x - fderiv ℝ F xStar‖ := by
            simp [Jx, Jstar, EuclideanSpace.toEuclideanCLM_fderivMatrix_stdBasis]
      _ = dist (fderiv ℝ F x) (fderiv ℝ F xStar) := by
            simp [dist_eq_norm]
      _ ≤ (γ : ℝ) * dist x xStar := by
            exact hLip.dist_le_mul (x := x) (y := xStar) hx hxStar
      _ = (γ : ℝ) * ‖x - xStar‖ := by
            simp [dist_eq_norm]
  have hsplit : Afd - Jstar = (Afd - Jx) + (Jx - Jstar) := by
    -- Split the perturbation around the current exact Jacobian before applying the triangle
    -- inequality.
    ext i j
    simp [Afd, Jx, Jstar]
  calc
    ‖finiteDifferenceJacobianMatrix coordBasis coordBasis F x hk -
        fderivMatrix coordBasis coordBasis F xStar‖
        = ‖(Afd - Jx) + (Jx - Jstar)‖ := by
            rw [show Afd - Jstar = (Afd - Jx) + (Jx - Jstar) by exact hsplit]
    _ ≤ ‖Afd - Jx‖ + ‖Jx - Jstar‖ := by
          have hAfdJx :
              ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                  (Afd - Jx)‖ = ‖Afd - Jx‖ := by
            simpa using
              (Matrix.l2_opNorm_toEuclideanCLM (Afd - Jx))
          have hJxJstar :
              ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                  (Jx - Jstar)‖ = ‖Jx - Jstar‖ := by
            simpa using
              (Matrix.l2_opNorm_toEuclideanCLM (Jx - Jstar))
          calc
            ‖(Afd - Jx) + (Jx - Jstar)‖
                = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                    (Afd - Jx) +
                    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                      (Jx - Jstar)‖ := by
                    simpa [map_add, map_sub] using
                      (Matrix.l2_opNorm_toEuclideanCLM ((Afd - Jx) + (Jx - Jstar))).symm
            _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                    (Afd - Jx)‖ +
                  ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                    (Jx - Jstar)‖ := norm_add_le _ _
            _ = ‖Afd - Jx‖ + ‖Jx - Jstar‖ := by
                  rw [hAfdJx, hJxJstar]
    _ ≤ Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) +
          (γ : ℝ) * ‖x - xStar‖ := by
          gcongr
    _ = (γ : ℝ) * ‖x - xStar‖ +
          Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) := by
          ring

/-- If the forward Jacobian perturbation times the root inverse bound `β` is below one
half, the forward Jacobian is a unit and its inverse norm is at most `2 * β`. -/
private lemma finiteDifferenceJacobian_isUnit_and_inv_l2_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x : EuclideanSpace ℝ (Fin n)) (r β hk : ℝ) (γ : NNReal)
    (hr : 0 < r) (hβ : 0 < β)
    (h_invertible : (fderiv ℝ F xStar).IsInvertible)
    (h_inverse_bound : ‖(fderiv ℝ F xStar).inverse‖ ≤ β)
    (hx : x ∈ Metric.ball xStar r)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hstep : ∀ j : Fin n, x + hk • coordBasis j ∈ Metric.ball xStar r)
    (hhk : hk ≠ 0)
    (hsmall :
      β *
          ((γ : ℝ) * ‖x - xStar‖ +
            Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) <
        1 / 2) :
    IsUnit (finiteDifferenceJacobianMatrix coordBasis coordBasis F x hk) ∧
      ‖(finiteDifferenceJacobianMatrix coordBasis coordBasis F x hk)⁻¹‖ ≤ 2 * β := by
  let Jstar := fderivMatrix coordBasis coordBasis F xStar
  let Afd := finiteDifferenceJacobianMatrix coordBasis coordBasis F x hk
  have hroot :
      IsUnit Jstar ∧ ‖Jstar⁻¹‖ ≤ β := by
    -- First package the root Jacobian invertibility in the exact matrix spelling used below.
    simpa [Jstar] using
      fderivMatrix_isUnit_and_inv_l2_le
        (F := F) (xStar := xStar) (β := β) h_invertible h_inverse_bound
  have hpert :
      ‖Jstar - Afd‖ ≤
        (γ : ℝ) * ‖x - xStar‖ +
          Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) := by
    calc
      ‖Jstar - Afd‖ = ‖Afd - Jstar‖ := norm_sub_rev Jstar Afd
      _ ≤ (γ : ℝ) * ‖x - xStar‖ +
          Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) := by
            simpa [Afd, Jstar] using
              finiteDifferenceJacobian_sub_root_l2_le
                (F := F) (xStar := xStar) (x := x) (r := r) (hk := hk) (γ := γ)
                hr hx hF hLip hstep hhk
  have hsmall_neumann :
      β *
          ((γ : ℝ) * ‖x - xStar‖ +
            Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) <
        1 := by
    -- The half-threshold implies the smallness needed for the Neumann bound.
    linarith
  cases n with
  | zero =>
    -- The zero-dimensional matrix space has a single element.
    have hAfd_one : Afd = 1 := Subsingleton.elim _ _
    have hAfd_inv_zero : (Afd⁻¹ : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
    have hAfd_isUnit : IsUnit Afd := by
      rw [hAfd_one]
      exact isUnit_one
    have hAfd_inv_bound : ‖(Afd⁻¹ : Matrix (Fin 0) (Fin 0) ℝ)‖ ≤ 2 * β := by
      rw [hAfd_inv_zero, norm_zero]
      nlinarith
    refine ⟨?_, ?_⟩
    · simpa [Afd] using hAfd_isUnit
    · simpa [Afd] using hAfd_inv_bound
  | succ n =>
    have hNormL2 :
        IsMatrixNorm (lpMatrixNorm (2 : ENNReal) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ) := by
      simpa [lpMatrixNorm] using
        (inducedMatrixNorm_isMatrixNorm
          (domainNorm := lpNorm (2 : ENNReal))
          (codomainNorm := lpNorm (2 : ENNReal)))
    have hSubL2 :
        MatrixNormSubmultiplicative
          (lpMatrixNorm (2 : ENNReal) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ) := by
      simpa using (lpMatrixNorm_isSubmultiplicative (n := n + 1) (p := (2 : ENNReal)))
    have hOneL2 :
        lpMatrixNorm (2 : ENNReal) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      simpa [lpMatrixNorm] using
        (inducedMatrixNorm_one (n := n + 1) (vectorNorm := lpNorm (2 : ENNReal)))
    have hroot_lp :
        lpMatrixNorm (2 : ENNReal) Jstar⁻¹ ≤ β := by
      rw [l2MatrixNorm_eq_l2OperatorNorm]
      exact hroot.2
    have hpert_lp :
        lpMatrixNorm (2 : ENNReal) (Jstar - Afd) ≤
          (γ : ℝ) * ‖x - xStar‖ +
            Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) := by
      rw [l2MatrixNorm_eq_l2OperatorNorm]
      exact hpert
    have hneumann :=
      Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le
        (N := lpMatrixNorm (2 : ENNReal))
        hNormL2 hSubL2 hOneL2
        (A := Jstar) (B := Afd)
        (α := β)
        (β := (γ : ℝ) * ‖x - xStar‖ +
          Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|))
        hroot.1 hroot_lp hpert_lp hsmall_neumann
    have hneumann_inv :
        ‖Afd⁻¹‖ ≤
          β /
            (1 -
              β *
                ((γ : ℝ) * ‖x - xStar‖ +
                  Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|))) := by
      have hneumann_inv_lp :
          lpMatrixNorm (2 : ENNReal) Afd⁻¹ ≤
            β /
              (1 -
                β *
                  ((γ : ℝ) * ‖x - xStar‖ +
                    Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|))) := hneumann.2
      rw [l2MatrixNorm_eq_l2OperatorNorm] at hneumann_inv_lp
      exact hneumann_inv_lp
    refine ⟨hneumann.1, ?_⟩
    -- Collapse the generic Neumann inverse bound to the source-style estimate `2 * β`.
    calc
      ‖Afd⁻¹‖ ≤
          β /
            (1 -
              β *
                ((γ : ℝ) * ‖x - xStar‖ +
                  Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|))) := hneumann_inv
      _ ≤ 2 * β := by
            have hden_pos :
                0 <
                  1 -
                    β *
                      ((γ : ℝ) * ‖x - xStar‖ +
                        Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) := by
              linarith
            have hhalf_le :
                (1 / 2 : ℝ) ≤
                  1 -
                    β *
                      ((γ : ℝ) * ‖x - xStar‖ +
                        Real.sqrt (((n + 1) * (n + 1) : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) := by
              linarith
            exact (div_le_iff₀ hden_pos).2 (by nlinarith)

/-- Near a root with invertible Lipschitz derivative, a uniform bound on the step
magnitudes by the residual norms implies a uniform bound by the error norms. -/
private lemma residualControl_implies_stepControlNearRoot
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ) (γ : NNReal)
    (hr : 0 < r)
    (h_contDiff : ContDiffOn ℝ 1 F (Metric.ball xStar r))
    (h_root : F xStar = 0)
    (h_invertible : (fderiv ℝ F xStar).IsInvertible)
    (h_lipschitz : LipschitzOnWith γ (fun x ↦ fderiv ℝ F x) (Metric.ball xStar r)) :
    ∃ εRes > 0, ∀ {hSeq : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)},
      (∀ k : ℕ, x k ∈ Metric.ball xStar εRes) →
      (∃ c2 > 0, ∀ k : ℕ, |hSeq k| ≤ c2 * ‖F (x k)‖) →
      ∃ c1 > 0, ∀ k : ℕ, |hSeq k| ≤ c1 * ‖x k - xStar‖ := by
  have hxStar_mem : xStar ∈ Metric.ball xStar r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hr
  rcases exists_localBiLipschitzBounds_of_fderiv_isInvertible
      (D := Metric.ball xStar r) (F := F) (x := xStar) (γ := γ)
      Metric.isOpen_ball (convex_ball xStar r) hxStar_mem h_contDiff h_lipschitz h_invertible with
    ⟨ε, α, β, hBounds⟩
  let εRes : ℝ := min ε (r / 2)
  have hεRes_pos : 0 < εRes := by
    -- Shrink the local residual radius so that every iterate also stays inside the working `r`-ball.
    dsimp [εRes]
    exact lt_min hBounds.eps_pos (half_pos hr)
  refine ⟨εRes, hεRes_pos, ?_⟩
  intro hSeq x hxSeq hres
  rcases hres with ⟨c2, hc2_pos, hc2⟩
  have hβ_pos : 0 < β := lt_trans hBounds.alpha_pos hBounds.alpha_lt_beta
  refine ⟨c2 * β, mul_pos hc2_pos hβ_pos, ?_⟩
  intro k
  have hxk_mem : x k ∈ Metric.ball xStar r := by
    -- The smaller ball `Metric.ball xStar εRes` sits inside the original working ball.
    have hxk_small : ‖x k - xStar‖ < εRes := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxSeq k
    have hxk_half : ‖x k - xStar‖ < r / 2 := lt_of_lt_of_le hxk_small (min_le_right _ _)
    have hxk_r : ‖x k - xStar‖ < r := by
      nlinarith
    simpa [Metric.mem_ball, dist_eq_norm] using hxk_r
  have hupper :
      ‖F (x k)‖ ≤ β * ‖x k - xStar‖ := by
    -- Apply the local upper bi-Lipschitz bound with `v = xStar` and `F xStar = 0`.
    have hxk_small : ‖x k - xStar‖ < εRes := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxSeq k
    have hmax :
        max ‖x k - xStar‖ ‖xStar - xStar‖ ≤ ε := by
      calc
        max ‖x k - xStar‖ ‖xStar - xStar‖ ≤ εRes := by
          simp [norm_nonneg, le_of_lt hxk_small]
        _ ≤ ε := min_le_left _ _
    simpa [h_root] using hBounds.upper hxk_mem hxStar_mem hmax
  -- Multiply the residual-control bound by the local `‖F y‖ ≤ β ‖y - xStar‖` estimate.
  calc
    |hSeq k| ≤ c2 * ‖F (x k)‖ := hc2 k
    _ ≤ c2 * (β * ‖x k - xStar‖) := by
          gcongr
    _ = (c2 * β) * ‖x k - xStar‖ := by ring

/-- If an iterate has error at most `ε` and its step has magnitude at most `h`, then
all forward samples lie in the ball of radius `r > ε + h`. -/
private lemma forwardSample_mem_ball_of_error_le
    (x xStar : EuclideanSpace ℝ (Fin n)) (η ε h r : ℝ) (j : Fin n)
    (hx : ‖x - xStar‖ ≤ ε)
    (hη : |η| ≤ h)
    (hεh_lt_r : ε + h < r) :
    x + η • coordBasis j ∈ Metric.ball xStar r := by
  have hcoordBasis_norm : ‖coordBasis j‖ = 1 := by
    -- The Euclidean coordinate basis vectors are unit vectors.
    change ‖(EuclideanSpace.basisFun (Fin n) ℝ) j‖ = 1
    simp
  have hnorm :
      ‖(x + η • coordBasis j) - xStar‖ ≤ ‖x - xStar‖ + ‖η • coordBasis j‖ := by
    have htriangle := norm_add_le (x - xStar) (η • coordBasis j)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htriangle
  have hη_nonneg : 0 ≤ h := le_trans (abs_nonneg η) hη
  have hbound :
      ‖(x + η • coordBasis j) - xStar‖ < r := by
    calc
      ‖(x + η • coordBasis j) - xStar‖ ≤ ‖x - xStar‖ + ‖η • coordBasis j‖ := hnorm
      _ = ‖x - xStar‖ + |η| := by
            rw [norm_smul, hcoordBasis_norm]
            simp
      _ ≤ ε + h := add_le_add hx hη
      _ < r := hεh_lt_r
  simpa [Metric.mem_ball, dist_eq_norm] using hbound

/-- Applying the inverse of a unit matrix cancels the action of that matrix on a
Euclidean vector. -/
private theorem toEuclideanLin_inv_toEuclideanCLM_apply
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A⁻¹)
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) v) = v := by
  change Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A v) = v
  rw [Matrix.toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The matrix difference between the derivative and a forward Jacobian acts as the
difference of the corresponding continuous linear maps. -/
private lemma finiteDifferenceJacobianCLMSub_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xk v : EuclideanSpace ℝ (Fin n))
    (Afd : Matrix (Fin n) (Fin n) ℝ) :
    (((fderiv ℝ F xk) -
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd) v) =
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (fderivMatrix coordBasis coordBasis F xk - Afd)) v) := by
  -- Route correction: normalize the CLM subtraction once at the owner level before any norm
  -- estimates, instead of asking later proofs to unfold `fderiv` and matrix transport inline.
  calc
    (((fderiv ℝ F xk) -
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd) v)
        = (fderiv ℝ F xk) v -
            ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd) v := by
            rfl
    _ = ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
            (fderivMatrix coordBasis coordBasis F xk) v) -
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd) v := by
            rw [EuclideanSpace.toEuclideanCLM_fderivMatrix_stdBasis (F := F) (x := xk)]
    _ = (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
            (fderivMatrix coordBasis coordBasis F xk - Afd)) v) := by
          simp [map_sub]

/-- The next Newton error is the inverse forward Jacobian applied to the sum of the
Taylor remainder and the Jacobian mismatch applied to the displacement to the root. -/
private lemma updateError_eq_inverseRemainder
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar xk xNext : EuclideanSpace ℝ (Fin n))
    (hk : ℝ)
    (h_root : F xStar = 0)
    (hAfd : IsUnit (finiteDifferenceJacobianMatrix coordBasis coordBasis F xk hk))
    (hNext :
      xNext =
        xk -
          Matrix.toEuclideanLin
            ((finiteDifferenceJacobianMatrix coordBasis coordBasis F xk hk)⁻¹)
            (F xk)) :
    xNext - xStar =
      Matrix.toEuclideanLin
        ((finiteDifferenceJacobianMatrix coordBasis coordBasis F xk hk)⁻¹)
        (F xStar - F xk - fderiv ℝ F xk (xStar - xk) +
          ((fderiv ℝ F xk) -
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                (finiteDifferenceJacobianMatrix coordBasis coordBasis F xk hk))
            (xStar - xk)) := by
  let Afd := finiteDifferenceJacobianMatrix coordBasis coordBasis F xk hk
  let AfdCLM :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd
  subst xNext
  have hcancel :
      Matrix.toEuclideanLin (Afd⁻¹) (AfdCLM (xk - xStar)) = xk - xStar := by
    -- Cancel the inverse finite-difference Jacobian against its transported action once, before
    -- rewriting the source remainder terms.
    simpa [Afd, AfdCLM] using
      toEuclideanLin_inv_toEuclideanCLM_apply (n := n) (A := Afd) hAfd (xk - xStar)
  calc
    xk - Matrix.toEuclideanLin (Afd⁻¹) (F xk) - xStar
        = (xk - xStar) - Matrix.toEuclideanLin (Afd⁻¹) (F xk) := by
            abel_nf
    _ = Matrix.toEuclideanLin (Afd⁻¹) (AfdCLM (xk - xStar)) -
          Matrix.toEuclideanLin (Afd⁻¹) (F xk) := by
            rw [hcancel]
    _ = Matrix.toEuclideanLin (Afd⁻¹) (AfdCLM (xk - xStar) - F xk) := by
          exact
            ((Matrix.toEuclideanLin (Afd⁻¹)).map_sub (AfdCLM (xk - xStar)) (F xk)).symm
    _ = Matrix.toEuclideanLin
          (Afd⁻¹)
          (F xStar - F xk - fderiv ℝ F xk (xStar - xk) +
            ((fderiv ℝ F xk) - AfdCLM) (xStar - xk)) := by
          have hflip :
              AfdCLM (xk - xStar) = -AfdCLM (xStar - xk) := by
            simp [AfdCLM, sub_eq_add_neg, map_add, map_neg]
          have hsub_apply :
              ((fderiv ℝ F xk) - AfdCLM) (xStar - xk) =
                fderiv ℝ F xk (xStar - xk) - AfdCLM (xStar - xk) := by
            rfl
          rw [hflip]
          rw [hsub_apply, h_root]
          abel_nf

/-- For an admissible forward sample and invertible stage Jacobian with inverse norm at
most `2 * β`, the next error is bounded by the current error times
`β * γ * ‖xk - xStar‖ + β * √(n * n) * γ * |hk|`. -/
lemma oneStepError_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar xk xNext : EuclideanSpace ℝ (Fin n))
    (r β hk : ℝ) (γ : NNReal)
    (hr : 0 < r)
    (h_root : F xStar = 0)
    (hx : xk ∈ Metric.ball xStar r)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hstep : ∀ j : Fin n, xk + hk • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ Metric.ball xStar r)
    (hhk : hk ≠ 0)
    (hAfd : IsUnit (finiteDifferenceJacobianMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F xk hk))
    (hAfdInv : ‖(finiteDifferenceJacobianMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F xk hk)⁻¹‖ ≤ 2 * β)
    (hNext :
      xNext =
        xk -
          Matrix.toEuclideanLin
            ((finiteDifferenceJacobianMatrix
              (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F xk hk)⁻¹)
            (F xk)) :
    ‖xNext - xStar‖ ≤
      (β * (γ : ℝ) * ‖xk - xStar‖ +
          β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hk|) *
        ‖xk - xStar‖ := by
  let Afd := finiteDifferenceJacobianMatrix coordBasis coordBasis F xk hk
  let Jx := fderivMatrix coordBasis coordBasis F xk
  let d : EuclideanSpace ℝ (Fin n) := xStar - xk
  have hβ_nonneg : 0 ≤ β := by
    -- The inverse-norm estimate forces the source constant `β` to be nonnegative.
    have hAfdInv' : ‖(Afd⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * β := by
      simpa [Afd] using hAfdInv
    have hnonneg : 0 ≤ ‖(Afd⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ := norm_nonneg _
    nlinarith
  have hxStar_mem : xStar ∈ Metric.ball xStar r := by
    simpa [Metric.mem_ball] using hr
  have hxd_eq : xk + d = xStar := by
    dsimp [d]
    abel_nf
  have hxd : xk + d ∈ Metric.ball xStar r := by
    -- The Taylor remainder is evaluated exactly at the root endpoint `xStar`.
    simpa [hxd_eq] using hxStar_mem
  have hTaylor :=
    norm_sub_sub_fderiv_add_le_of_lipschitzOnWith
      (Metric.ball xStar r) F xk d γ
      Metric.isOpen_ball (convex_ball xStar r) hx hF hLip hxd
  have hRemainder :
      ‖F xStar - F xk - fderiv ℝ F xk d‖ ≤ ((γ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
    -- Keep the first-order Taylor remainder in the exact source spelling `F xStar - F xk - J(xk)d`.
    simpa [hxd_eq, d, h_root] using hTaylor
  have hMismatchOp :
      ‖(fderiv ℝ F xk) -
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd‖ =
        ‖Jx - Afd‖ := by
    have hCLMSub :
        (fderiv ℝ F xk) -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd =
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
            (Jx - Afd) := by
      -- Compare both continuous linear maps pointwise in Euclidean coordinates.
      ext v i
      simpa [Jx] using
        congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i)
          (finiteDifferenceJacobianCLMSub_apply
            (n := n) (F := F) (xk := xk) (v := v) (Afd := Afd))
    -- Rewrite the CLM-side mismatch once to the matrix difference controlled by
    -- `finiteDifferenceJacobianL2Error_le`.
    calc
      ‖(fderiv ℝ F xk) -
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd‖
          =
            ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                (Jx - Afd)‖ := by
                rw [hCLMSub]
      _ = ‖Jx - Afd‖ := by
            simpa using Matrix.l2_opNorm_toEuclideanCLM (Jx - Afd)
  have hMismatchNorm :
      ‖((fderiv ℝ F xk) -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd) d‖ ≤
        (Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) * ‖d‖ := by
    -- Combine the operator norm bound on the mismatch with the finite-difference
    -- Jacobian error estimate.
    calc
      ‖((fderiv ℝ F xk) -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd) d‖
          ≤
            ‖(fderiv ℝ F xk) -
                (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd‖ * ‖d‖ := by
              exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖Jx - Afd‖ * ‖d‖ := by
            rw [hMismatchOp]
      _ = ‖Afd - Jx‖ * ‖d‖ := by
            rw [norm_sub_rev Jx Afd]
      _ ≤
          (Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) * ‖d‖ := by
            gcongr
            simpa [Afd, Jx] using
              finiteDifferenceJacobianL2Error_le
                (F := F) (xStar := xStar) (x := xk) (r := r) (h := hk) (γ := γ)
                hx hF hLip hstep hhk
  have hAinvNorm :
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Afd⁻¹)‖ ≤
        2 * β := by
    -- Move the inverse-norm estimate from the matrix `ℓ₂` norm to the CLM operator norm.
    have hAfdInv' : ‖(Afd⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * β := by
      simpa [Afd] using hAfdInv
    calc
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Afd⁻¹)‖
          = ‖(Afd⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ := by
              simpa using Matrix.l2_opNorm_toEuclideanCLM (Afd⁻¹)
      _ ≤ 2 * β := hAfdInv'
  have hNormRev : ‖d‖ = ‖xk - xStar‖ := by
    simpa [d] using norm_sub_rev xStar xk
  calc
    ‖xNext - xStar‖
        =
          ‖Matrix.toEuclideanLin
              (Afd⁻¹)
              (F xStar - F xk - fderiv ℝ F xk d +
                ((fderiv ℝ F xk) -
                    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd)
                  d)‖ := by
              rw [updateError_eq_inverseRemainder
                (n := n) (F := F) (xStar := xStar) (xk := xk) (xNext := xNext)
                (hk := hk) h_root hAfd hNext]
    _ = ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Afd⁻¹))
            (F xStar - F xk - fderiv ℝ F xk d +
              ((fderiv ℝ F xk) -
                  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd)
                d)‖ := by
          rfl
    _ ≤ ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Afd⁻¹))‖ *
          ‖(F xStar - F xk - fderiv ℝ F xk d +
              ((fderiv ℝ F xk) -
                  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd)
                d)‖ := by
          exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Afd⁻¹))‖ *
          (‖F xStar - F xk - fderiv ℝ F xk d‖ +
            ‖(((fderiv ℝ F xk) -
                  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) Afd)
                d)‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤
        (2 * β) *
          (((γ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) +
            (Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) * ‖d‖) := by
          have hsum_nonneg :
              0 ≤
                ((γ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) +
                  (Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) * ‖d‖ := by
            positivity
          gcongr
    _ = (β * (γ : ℝ) * ‖d‖ +
          β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hk|) * ‖d‖ := by
          ring
    _ = (β * (γ : ℝ) * ‖xk - xStar‖ +
          β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hk|) * ‖xk - xStar‖ := by
          rw [hNormRev]

/-- The uniform quarter-threshold on the ball radius and step bound implies the
strict half-threshold for the stage Jacobian perturbation. -/
private lemma finiteDifferenceStageSmallness_lt_half
    (β : ℝ) (γ : NNReal) (xk xStar : EuclideanSpace ℝ (Fin n)) (ε h hk : ℝ)
    (hβ : 0 < β)
    (hx : ‖xk - xStar‖ ≤ ε)
    (hhk : |hk| ≤ h)
    (hh_pos : 0 < h)
    (hfactor :
      β * ((γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h) ≤ 1 / 4) :
    β *
        ((γ : ℝ) * ‖xk - xStar‖ +
          Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) <
      1 / 2 := by
  have hβ_nonneg : 0 ≤ β := le_of_lt hβ
  have hγ_nonneg : 0 ≤ (γ : ℝ) := by
    exact_mod_cast (show 0 ≤ γ from γ.2)
  have hh_nonneg : 0 ≤ h := le_of_lt hh_pos
  have hhalf_hk :
      ((γ : ℝ) / 2) * |hk| ≤ (γ : ℝ) * h := by
    nlinarith
  have hinner_le :
      (γ : ℝ) * ‖xk - xStar‖ +
          Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) ≤
        (γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h := by
    have hfirst : (γ : ℝ) * ‖xk - xStar‖ ≤ (γ : ℝ) * ε := by
      gcongr
    have hsecond :
        Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|) ≤
          Real.sqrt ((n * n : ℕ) : ℝ) * ((γ : ℝ) * h) := by
      exact mul_le_mul_of_nonneg_left hhalf_hk (Real.sqrt_nonneg _)
    linarith
  have hstage_le :
      β *
          ((γ : ℝ) * ‖xk - xStar‖ +
            Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hk|)) ≤
        β * ((γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h) := by
    exact mul_le_mul_of_nonneg_left hinner_le hβ_nonneg
  have hquarter_lt_half : (1 / 4 : ℝ) < 1 / 2 := by
    norm_num
  exact lt_of_le_of_lt (hstage_le.trans hfactor) hquarter_lt_half

/-- A factorized one-step estimate gives quadratic convergence if the step
magnitudes are bounded by a constant times the current errors. -/
private theorem quadratic_of_step_factor
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ}
    {A B c : ℝ}
    (hTendsto : Tendsto x atTop (𝓝 xStar))
    (_hA_nonneg : 0 ≤ A)
    (hB_nonneg : 0 ≤ B)
    (_hc_nonneg : 0 ≤ c)
    (hBound :
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤
        (A * ‖x k - xStar‖ + B * |hSeq k|) * ‖x k - xStar‖)
    (hStep : ∀ k : ℕ, |hSeq k| ≤ c * ‖x k - xStar‖) :
    HasQuadraticConvergenceTo x xStar := by
  let C : ℝ := A + B * c
  refine HasQuadraticConvergenceTo.ofEventuallyBound hTendsto C
    (Filter.Eventually.of_forall ?_)
  intro k
  have hinner :
      A * ‖x k - xStar‖ + B * |hSeq k| ≤ C * ‖x k - xStar‖ := by
    calc
      A * ‖x k - xStar‖ + B * |hSeq k|
          ≤ A * ‖x k - xStar‖ + B * (c * ‖x k - xStar‖) := by
              gcongr
              exact hStep k
      _ = C * ‖x k - xStar‖ := by
            dsimp [C]
            ring
  calc
    ‖x (k + 1) - xStar‖
        ≤ (A * ‖x k - xStar‖ + B * |hSeq k|) * ‖x k - xStar‖ := hBound k
    _ ≤ (C * ‖x k - xStar‖) * ‖x k - xStar‖ := by
          gcongr
    _ = C * ‖x k - xStar‖ ^ (2 : ℕ) := by
          rw [pow_two]
          ring

/-- Under the uniform smallness bound, the recursive forward finite-difference Newton
iterates stay in the initial ball, all forward samples stay in the working ball, and
all stage Jacobians are units with inverse norm at most `2 * β`. The error contracts
by a factor of one half at every step. -/
lemma iterates_smallBall_spec
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (r β ε h : ℝ) (γ : NNReal)
    (hr : 0 < r)
    (hβ : 0 < β)
    (hε_pos : 0 < ε)
    (hh_pos : 0 < h)
    (hεh_lt_r : ε + h < r)
    (hfactor : β * ((γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h) ≤ 1 / 4)
    (h_root : F xStar = 0)
    (h_invertible : (fderiv ℝ F xStar).IsInvertible)
    (h_inverse_bound : ‖(fderiv ℝ F xStar).inverse‖ ≤ β)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    {x0 : EuclideanSpace ℝ (Fin n)} {hSeq : ℕ → ℝ}
    (hx0 : ‖x0 - xStar‖ < ε)
    (hsteps : AdmissibleSteps hSeq h) :
    let x := iterates F hSeq x0
    ∀ k : ℕ,
      ‖x k - xStar‖ ≤ ε ∧
      x k ∈ Metric.ball xStar ε ∧
      (∀ j : Fin n, x k + hSeq k • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ Metric.ball xStar r) ∧
      IsUnit (finiteDifferenceJacobianMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k)) ∧
      ‖(finiteDifferenceJacobianMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))⁻¹‖ ≤ 2 * β ∧
      ‖x (k + 1) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ := by
  dsimp
  set x : ℕ → EuclideanSpace ℝ (Fin n) := iterates F hSeq x0
  have hGenerated : Generated F x hSeq x0 := by
    -- Use the primitive-recursive finite-difference Newton orbit as the canonical generated
    -- sequence throughout the induction.
    simpa [x] using iterates_generated F hSeq x0
  have hβ_nonneg : 0 ≤ β := le_of_lt hβ
  have hε_lt_r : ε < r := by
    nlinarith
  have hcoeff_quarter :
      ∀ k : ℕ,
        ‖x k - xStar‖ ≤ ε →
          β * (γ : ℝ) * ‖x k - xStar‖ +
              β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq k| ≤
            1 / 4 := by
    intro k hkNorm
    have hinner :
        (γ : ℝ) * ‖x k - xStar‖ +
            Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq k| ≤
          (γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h := by
      gcongr
      exact AdmissibleSteps.le hsteps k
    calc
      β * (γ : ℝ) * ‖x k - xStar‖ +
          β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq k|
          = β *
              ((γ : ℝ) * ‖x k - xStar‖ +
                Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq k|) := by
              ring
      _ ≤ β * ((γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h) := by
            gcongr
      _ ≤ 1 / 4 := hfactor
  intro k
  induction k with
  | zero =>
      have hxzero : x 0 = x0 := hGenerated.start_eq
      have hx0_le : ‖x 0 - xStar‖ ≤ ε := by
        rw [hxzero]
        exact le_of_lt hx0
      have hx0_ball : x 0 ∈ Metric.ball xStar ε := by
        rw [hxzero]
        simpa [Metric.mem_ball, dist_eq_norm] using hx0
      have hforward0 :
          ∀ j : Fin n, x 0 + hSeq 0 • coordBasis j ∈ Metric.ball xStar r := by
        intro j
        -- The initial error and the global step bound keep every forward sample inside the
        -- working `r`-ball.
        rw [hxzero]
        exact
          forwardSample_mem_ball_of_error_le
            x0 xStar (hSeq 0) ε h r j hx0_le
            (AdmissibleSteps.le hsteps 0) hεh_lt_r
      have hx0_r : x 0 ∈ Metric.ball xStar r :=
        Metric.ball_subset_ball (le_of_lt hε_lt_r) hx0_ball
      have hh0 : hSeq 0 ≠ 0 := by
        exact abs_ne_zero.mp (ne_of_gt (AdmissibleSteps.pos hsteps 0))
      have hsmall0 :
          β *
              ((γ : ℝ) * ‖x 0 - xStar‖ +
                Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hSeq 0|)) <
            1 / 2 := by
        -- Route correction: use the dedicated scalar bridge instead of replaying `nlinarith`
        -- against the global `(ε,h)` choice at each stage.
        exact
          finiteDifferenceStageSmallness_lt_half
            (n := n) (β := β) (γ := γ) (xk := x 0) (xStar := xStar)
            (ε := ε) (h := h) (hk := hSeq 0)
            hβ hx0_le (AdmissibleSteps.le hsteps 0) hh_pos hfactor
      have hAfd0 :
          IsUnit (finiteDifferenceJacobianMatrix coordBasis coordBasis F (x 0) (hSeq 0)) ∧
            ‖(finiteDifferenceJacobianMatrix coordBasis coordBasis F (x 0) (hSeq 0))⁻¹‖ ≤
              2 * β := by
        -- The stagewise Neumann bound makes the initial finite-difference Jacobian invertible.
        exact
          finiteDifferenceJacobian_isUnit_and_inv_l2_le
            (n := n) (F := F) (xStar := xStar) (x := x 0) (r := r) (β := β)
            (hk := hSeq 0) (γ := γ)
            hr hβ h_invertible h_inverse_bound hx0_r hF hLip hforward0 hh0 hsmall0
      have hNext0 :
          x 1 =
            x 0 -
              Matrix.toEuclideanLin
                ((finiteDifferenceJacobianMatrix coordBasis coordBasis F (x 0) (hSeq 0))⁻¹)
                (F (x 0)) := by
        simpa [x] using hGenerated.next_eq 0
      have honeStep0 :
          ‖x 1 - xStar‖ ≤
            (β * (γ : ℝ) * ‖x 0 - xStar‖ +
                β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq 0|) *
              ‖x 0 - xStar‖ := by
        -- Invoke the stabilized one-step source estimate at the initial iterate.
        exact
          oneStepError_le
            (n := n) (F := F) (xStar := xStar) (xk := x 0) (xNext := x 1)
            (r := r) (β := β) (hk := hSeq 0) (γ := γ)
            hr h_root hx0_r hF hLip hforward0 hh0 hAfd0.1 hAfd0.2 hNext0
      have hcontract0 :
          ‖x 1 - xStar‖ ≤ (1 / 2 : ℝ) * ‖x 0 - xStar‖ := by
        calc
          ‖x 1 - xStar‖
              ≤
                (β * (γ : ℝ) * ‖x 0 - xStar‖ +
                    β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq 0|) *
                  ‖x 0 - xStar‖ := honeStep0
          _ ≤ (1 / 4 : ℝ) * ‖x 0 - xStar‖ := by
                exact mul_le_mul_of_nonneg_right (hcoeff_quarter 0 hx0_le) (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖x 0 - xStar‖ := by
                nlinarith [norm_nonneg (x 0 - xStar)]
      exact ⟨hx0_le, hx0_ball, hforward0, hAfd0.1, hAfd0.2, hcontract0⟩
  | succ k hk =>
      rcases hk with ⟨hkNorm, hkBall, hkForward, hkUnit, hkInv, hkContract⟩
      have hkNext_lt : ‖x (k + 1) - xStar‖ < ε := by
        have hkBallNorm : ‖x k - xStar‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hkBall
        -- The already proved contraction keeps the next iterate strictly inside the same `ε`-ball.
        nlinarith [hkContract, hkBallNorm, hε_pos]
      have hkNext_le : ‖x (k + 1) - xStar‖ ≤ ε := le_of_lt hkNext_lt
      have hkNext_ball : x (k + 1) ∈ Metric.ball xStar ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hkNext_lt
      have hkNext_forward :
          ∀ j : Fin n, x (k + 1) + hSeq (k + 1) • coordBasis j ∈ Metric.ball xStar r := by
        intro j
        -- Once the next iterate is back in the small ball, every forward sample stays in the
        -- larger working ball by the same radius estimate.
        exact
          forwardSample_mem_ball_of_error_le
            (x (k + 1)) xStar (hSeq (k + 1)) ε h r j
            hkNext_le (AdmissibleSteps.le hsteps (k + 1)) hεh_lt_r
      have hkNext_r : x (k + 1) ∈ Metric.ball xStar r :=
        Metric.ball_subset_ball (le_of_lt hε_lt_r) hkNext_ball
      have hhkNext : hSeq (k + 1) ≠ 0 := by
        exact abs_ne_zero.mp (ne_of_gt (AdmissibleSteps.pos hsteps (k + 1)))
      have hsmallNext :
          β *
              ((γ : ℝ) * ‖x (k + 1) - xStar‖ +
                Real.sqrt ((n * n : ℕ) : ℝ) * (((γ : ℝ) / 2) * |hSeq (k + 1)|)) <
            1 / 2 := by
        exact
          finiteDifferenceStageSmallness_lt_half
            (n := n) (β := β) (γ := γ) (xk := x (k + 1)) (xStar := xStar)
            (ε := ε) (h := h) (hk := hSeq (k + 1))
            hβ hkNext_le (AdmissibleSteps.le hsteps (k + 1)) hh_pos hfactor
      have hAfdNext :
          IsUnit
              (finiteDifferenceJacobianMatrix coordBasis coordBasis F (x (k + 1))
                (hSeq (k + 1))) ∧
            ‖(finiteDifferenceJacobianMatrix coordBasis coordBasis F (x (k + 1))
                (hSeq (k + 1)))⁻¹‖ ≤
              2 * β := by
        -- Reapply the Neumann perturbation argument at the next iterate.
        exact
          finiteDifferenceJacobian_isUnit_and_inv_l2_le
            (n := n) (F := F) (xStar := xStar) (x := x (k + 1)) (r := r) (β := β)
            (hk := hSeq (k + 1)) (γ := γ)
            hr hβ h_invertible h_inverse_bound hkNext_r hF hLip hkNext_forward hhkNext
            hsmallNext
      have hNextSucc :
          x (k + 2) =
            x (k + 1) -
              Matrix.toEuclideanLin
                ((finiteDifferenceJacobianMatrix coordBasis coordBasis F (x (k + 1))
                    (hSeq (k + 1)))⁻¹)
                (F (x (k + 1))) := by
        simpa [x, Nat.succ_eq_add_one, add_assoc] using hGenerated.next_eq (k + 1)
      have honeStepSucc :
          ‖x (k + 2) - xStar‖ ≤
            (β * (γ : ℝ) * ‖x (k + 1) - xStar‖ +
                β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq (k + 1)|) *
              ‖x (k + 1) - xStar‖ := by
        -- The one-step recurrence is now available at every stage in the induction.
        exact
          oneStepError_le
            (n := n) (F := F) (xStar := xStar) (xk := x (k + 1)) (xNext := x (k + 2))
            (r := r) (β := β) (hk := hSeq (k + 1)) (γ := γ)
            hr h_root hkNext_r hF hLip hkNext_forward hhkNext hAfdNext.1 hAfdNext.2 hNextSucc
      have hcontractSucc :
          ‖x (k + 2) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x (k + 1) - xStar‖ := by
        calc
          ‖x (k + 2) - xStar‖
              ≤
                (β * (γ : ℝ) * ‖x (k + 1) - xStar‖ +
                    β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq (k + 1)|) *
                  ‖x (k + 1) - xStar‖ := honeStepSucc
          _ ≤ (1 / 4 : ℝ) * ‖x (k + 1) - xStar‖ := by
                exact
                  mul_le_mul_of_nonneg_right
                    (hcoeff_quarter (k + 1) hkNext_le) (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖x (k + 1) - xStar‖ := by
                nlinarith [norm_nonneg (x (k + 1) - xStar)]
      exact ⟨hkNext_le, hkNext_ball, hkNext_forward, hAfdNext.1, hAfdNext.2, hcontractSucc⟩

/-- Under the small-ball initialization and step bounds, the recursive forward
finite-difference Newton iterates satisfy the factorized one-step error estimate
at every stage. -/
lemma iterates_oneStepError_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (r β ε h : ℝ) (γ : NNReal)
    (hr : 0 < r)
    (hβ : 0 < β)
    (hε_pos : 0 < ε)
    (hh_pos : 0 < h)
    (hεh_lt_r : ε + h < r)
    (hfactor : β * ((γ : ℝ) * ε + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * h) ≤ 1 / 4)
    (h_root : F xStar = 0)
    (h_invertible : (fderiv ℝ F xStar).IsInvertible)
    (h_inverse_bound : ‖(fderiv ℝ F xStar).inverse‖ ≤ β)
    (hF : DifferentiableOn ℝ F (Metric.ball xStar r))
    (hLip : LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    {x0 : EuclideanSpace ℝ (Fin n)} {hSeq : ℕ → ℝ}
    (hx0 : ‖x0 - xStar‖ < ε)
    (hsteps : AdmissibleSteps hSeq h) :
    let x := iterates F hSeq x0
    ∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ≤
        (β * (γ : ℝ) * ‖x k - xStar‖ +
            β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * |hSeq k|) *
          ‖x k - xStar‖ := by
  dsimp
  set x : ℕ → EuclideanSpace ℝ (Fin n) := iterates F hSeq x0
  have hGenerated : Generated F x hSeq x0 := by
    -- Freeze the primitive-recursive orbit once so every later stage can reuse its update rule.
    simpa [x] using iterates_generated F hSeq x0
  have hε_lt_r : ε < r := by
    nlinarith
  have hSmall :=
    iterates_smallBall_spec
      (n := n) (F := F) (xStar := xStar) (r := r) (β := β) (ε := ε) (h := h)
      (γ := γ) hr hβ hε_pos hh_pos hεh_lt_r hfactor h_root h_invertible
      h_inverse_bound hF hLip hx0 hsteps
  intro k
  rcases hSmall k with ⟨_, hkBall, hkForward, hkUnit, hkInv, _⟩
  have hk_r : x k ∈ Metric.ball xStar r :=
    Metric.ball_subset_ball (le_of_lt hε_lt_r) hkBall
  have hhk : hSeq k ≠ 0 := by
    exact abs_ne_zero.mp (ne_of_gt (AdmissibleSteps.pos hsteps k))
  have hNext :
      x (k + 1) =
        x k -
          Matrix.toEuclideanLin
            ((finiteDifferenceJacobianMatrix coordBasis coordBasis F (x k) (hSeq k))⁻¹)
            (F (x k)) := by
    -- Reuse the canonical recursive update instead of rebuilding the iterate equation locally.
    simpa [x] using hGenerated.next_eq k
  -- Apply the stabilized one-step estimate at stage `k` using the already established orbit data.
  exact
    oneStepError_le
      (n := n) (F := F) (xStar := xStar) (xk := x k) (xNext := x (k + 1))
      (r := r) (β := β) (hk := hSeq k) (γ := γ)
      hr h_root hk_r hF hLip hkForward hhk hkUnit hkInv hNext

/-- For a continuously differentiable map on an open convex set containing a ball
around a root, assume its derivative is Lipschitz on the ball and invertible at the
root with inverse norm bounded by `β`. Sufficiently close initial points and
uniformly small nonzero signed steps give a well-defined forward finite-difference
Newton run converging linearly. The convergence is superlinear for steps tending
to zero and quadratic under a uniform step bound by either the error or the residual. -/
theorem exists_localConvergence
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) (r β : ℝ) (γ : NNReal)
    (hD_open : IsOpen D) (hD_convex : Convex ℝ D)
    (hr : 0 < r) (hβ : 0 < β)
    (h_ball : Metric.ball xStar r ⊆ D)
    (h_contDiff : ContDiffOn ℝ 1 F D)
    (h_root : F xStar = 0)
    (h_invertible : (fderiv ℝ F xStar).IsInvertible)
    (h_inverse_bound : ‖(fderiv ℝ F xStar).inverse‖ ≤ β)
    (h_lipschitz : LipschitzOnWith γ (fun x ↦ fderiv ℝ F x) (Metric.ball xStar r)) :
    ∃ ε > 0, ∃ h > 0, ∀ x0 : EuclideanSpace ℝ (Fin n), ‖x0 - xStar‖ < ε →
      ∀ hSeq : ℕ → ℝ, AdmissibleSteps hSeq h →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n), LocalConvergence F D x hSeq x0 xStar := by
  have hFball : ContDiffOn ℝ 1 F (Metric.ball xStar r) := h_contDiff.mono h_ball
  have hF : DifferentiableOn ℝ F (Metric.ball xStar r) := hFball.differentiableOn_one
  obtain ⟨εRes, hεRes_pos, hResidualControl⟩ :=
    residualControl_implies_stepControlNearRoot F xStar r γ
      hr hFball h_root h_invertible h_lipschitz
  let A : ℝ := β * (γ : ℝ)
  let B : ℝ := β * Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ)
  let K : ℝ := A + B
  let δ : ℝ := min (r / 4) (min εRes (1 / (4 * (K + 1))))
  have hδ_pos : 0 < δ := by
    -- One small radius simultaneously satisfies the contraction and residual-control constraints.
    dsimp [δ]
    refine lt_min (by positivity) ?_
    refine lt_min hεRes_pos ?_
    positivity
  have hδ_le_r_quarter : δ ≤ r / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ_le_εRes : δ ≤ εRes := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_small : δ ≤ 1 / (4 * (K + 1)) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hK_nonneg : 0 ≤ K := by
    -- Both coefficients in the source recurrence are nonnegative.
    dsimp [K, A, B]
    positivity
  have hK_one_pos : 0 < K + 1 := by
    nlinarith
  have hδ_lt_r : δ < r := by
    nlinarith
  have hδδ_lt_r : δ + δ < r := by
    nlinarith
  have hfactor :
      β * ((γ : ℝ) * δ + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * δ) ≤ 1 / 4 := by
    -- Route correction: isolate the scalar radius arithmetic once, instead of mixing it into the
    -- convergence packaging below.
    calc
      β * ((γ : ℝ) * δ + Real.sqrt ((n * n : ℕ) : ℝ) * (γ : ℝ) * δ)
          = K * δ := by
              dsimp [K, A, B]
              ring
      _ ≤ K * (1 / (4 * (K + 1))) := by
            exact mul_le_mul_of_nonneg_left hδ_le_small hK_nonneg
      _ ≤ 1 / 4 := by
            have hK_le : K ≤ K + 1 := by
              linarith
            have hratio : K * (1 / (K + 1)) ≤ 1 := by
              have hmul :=
                mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 1 / (K + 1))
              simpa [hK_one_pos.ne', mul_assoc, mul_left_comm, mul_comm] using hmul
            calc
              K * (1 / (4 * (K + 1))) = (1 / 4 : ℝ) * (K * (1 / (K + 1))) := by
                field_simp [hK_one_pos.ne']
              _ ≤ (1 / 4 : ℝ) * 1 := by
                    exact mul_le_mul_of_nonneg_left hratio (by positivity)
              _ = 1 / 4 := by ring
  refine ⟨δ, hδ_pos, δ, hδ_pos, ?_⟩
  intro x0 hx0 hSeq hsteps
  let x : ℕ → EuclideanSpace ℝ (Fin n) := iterates F hSeq x0
  have hGenerated : Generated F x hSeq x0 := by
    -- Use the canonical primitive-recursive orbit as the unique witness sequence.
    simpa [x] using iterates_generated F hSeq x0
  have hSmall :=
    iterates_smallBall_spec
      (n := n) (F := F) (xStar := xStar) (r := r) (β := β) (ε := δ) (h := δ)
      (γ := γ) hr hβ hδ_pos hδ_pos hδδ_lt_r hfactor h_root h_invertible
      h_inverse_bound hF h_lipschitz hx0 hsteps
  have hRec :=
    iterates_oneStepError_le
      (n := n) (F := F) (xStar := xStar) (r := r) (β := β) (ε := δ) (h := δ)
      (γ := γ) hr hβ hδ_pos hδ_pos hδδ_lt_r hfactor h_root h_invertible
      h_inverse_bound hF h_lipschitz hx0 hsteps
  have hMemDomain : ∀ k : ℕ, x k ∈ D := by
    intro k
    rcases hSmall k with ⟨_, hkBall, _, _, _, _⟩
    exact h_ball (Metric.ball_subset_ball (le_of_lt hδ_lt_r) hkBall)
  have hStepMemDomain : ∀ k : ℕ, ∀ j : Fin n, x k + hSeq k • coordBasis j ∈ D := by
    intro k j
    rcases hSmall k with ⟨_, _, hkForward, _, _, _⟩
    exact h_ball (hkForward j)
  have hJacobianUnit :
      ∀ k : ℕ, IsUnit (finiteDifferenceJacobianMatrix coordBasis coordBasis F (x k) (hSeq k)) := by
    intro k
    rcases hSmall k with ⟨_, _, _, hkUnit, _, _⟩
    exact hkUnit
  have hContraction :
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ := by
    intro k
    rcases hSmall k with ⟨_, _, _, _, _, hkContract⟩
    exact hkContract
  have hTendsto : Tendsto x atTop (𝓝 xStar) := by
    -- Linear convergence already follows from the uniform `1/2` contraction of the error norms.
    refine tendsto_of_norm_error_contracts (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) ?_
    exact hContraction
  have hErrorTendsto : Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    -- Convergence of the orbit to `xStar` turns into convergence of the error norms to `0`.
    have hSubAtStar :
        Tendsto (fun k : ℕ ↦ x k - xStar) atTop (𝓝 (xStar - xStar)) := by
      exact hTendsto.sub tendsto_const_nhds
    have hSub : Tendsto (fun k : ℕ ↦ x k - xStar) atTop (𝓝 0) := by
      simpa using hSubAtStar
    have hNormComp :
        Tendsto ((fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖) ∘ fun k : ℕ ↦ x k - xStar) atTop (𝓝 ‖(0 : EuclideanSpace ℝ (Fin n))‖) :=
      continuous_norm.continuousAt.tendsto.comp hSub
    have hNormEq :
        (fun k : ℕ ↦ ‖x k - xStar‖) = ((fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖) ∘ fun k : ℕ ↦ x k - xStar) := by
      ext k
      rfl
    simpa [hNormEq] using hNormComp
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hRecAB :
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤
        (A * ‖x k - xStar‖ + B * |hSeq k|) * ‖x k - xStar‖ := by
    intro k
    simpa [A, B, mul_assoc, mul_left_comm, mul_comm] using hRec k
  have hWellDefined := WellDefinedOn.ofGenerated hGenerated hMemDomain hStepMemDomain hJacobianUnit
  refine ⟨x, LocalConvergence.ofSeparateControls hWellDefined
    ⟨hTendsto, 1 / 2, by norm_num, hContraction⟩ ?_ ?_ ?_⟩
  · intro hstepsZero
    let a : ℕ → ℝ := fun k ↦ A * ‖x k - xStar‖ + B * |hSeq k|
    have haNonneg : ∀ k : ℕ, 0 ≤ a k := by
      intro k
      dsimp [a]
      positivity
    have haTendsto : Tendsto a atTop (𝓝 0) := by
      -- The superlinear factor is the sum of an error term and a step-size term, both tending to
      -- `0`.
      have hStepAbs : Tendsto (fun k : ℕ ↦ |hSeq k|) atTop (𝓝 0) := by
        have hAbsComp : Tendsto (abs ∘ hSeq) atTop (𝓝 |(0 : ℝ)|) :=
          continuous_abs.continuousAt.tendsto.comp hstepsZero
        have hAbsEq : (fun k : ℕ ↦ |hSeq k|) = abs ∘ hSeq := by
          ext k
          rfl
        simpa [hAbsEq] using hAbsComp
      have hTerm1AtZero :
          Tendsto (fun k : ℕ ↦ A * ‖x k - xStar‖) atTop (𝓝 (A * 0)) :=
        tendsto_const_nhds.mul hErrorTendsto
      have hTerm1 : Tendsto (fun k : ℕ ↦ A * ‖x k - xStar‖) atTop (𝓝 0) := by
        simpa using hTerm1AtZero
      have hTerm2AtZero :
          Tendsto (fun k : ℕ ↦ B * |hSeq k|) atTop (𝓝 (B * 0)) :=
        tendsto_const_nhds.mul hStepAbs
      have hTerm2 : Tendsto (fun k : ℕ ↦ B * |hSeq k|) atTop (𝓝 0) := by
        simpa using hTerm2AtZero
      simpa [a] using hTerm1.add hTerm2
    -- Feed the vanishing factor sequence into the generic superlinear packaging lemma.
    refine HasSuperlinearConvergenceTo.ofTendstoFactor hTendsto haTendsto haNonneg ?_
    intro k
    simpa [a] using hRecAB k
  · intro hstep
    rcases hstep with ⟨c1, hc1_pos, hc1⟩
    exact
      quadratic_of_step_factor
        (hTendsto := hTendsto) (_hA_nonneg := hA_nonneg) (hB_nonneg := hB_nonneg)
        (_hc_nonneg := le_of_lt hc1_pos) (hBound := hRecAB) (hStep := hc1)
  · intro hres
    have hResidualStep := hResidualControl (hSeq := hSeq) (x := x) (by
      intro k
      exact Metric.ball_subset_ball hδ_le_εRes (hSmall k).2.1) hres
    rcases hResidualStep with ⟨c1, hc1_pos, hc1⟩
    exact
      quadratic_of_step_factor
        (hTendsto := hTendsto) (_hA_nonneg := hA_nonneg) (hB_nonneg := hB_nonneg)
        (_hc_nonneg := le_of_lt hc1_pos) (hBound := hRecAB) (hStep := hc1)

end FiniteDifferenceNewton
