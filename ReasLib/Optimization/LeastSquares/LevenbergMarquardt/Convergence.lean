/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
public import ReasLib.Analysis.Calculus.Gradient.CriticalPoint
public import ReasLib.Optimization.LeastSquares.LevenbergMarquardt.Armijo
public import ReasLib.Optimization.LeastSquares.NormalEquation
import ReasLib.Analysis.Calculus.DerivativeSign
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Optimization.LineSearch.Profile
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationarity of Levenberg–Marquardt subsequential limits

Consider a convergent subsequence of a scaled Levenberg–Marquardt run with
Armijo backtracking. If the corresponding regularized normal matrices converge
to a positive definite matrix and the residual satisfies the stated
differentiability assumptions, the subsequential limit is a critical point of
the half-squared residual norm. The proof uses the limiting search direction
and Armijo sufficient decrease to rule out a nonzero gradient.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

noncomputable section

open Filter Matrix Set
open scoped LeastSquares Topology

namespace LevenbergMarquardt.ArmijoRun

variable {m n : ℕ}

/-- The scaled Levenberg–Marquardt direction is minus the inverse regularized
normal matrix applied to the least-squares gradient. -/
private theorem scaledDirection_eq_neg_inv_apply_gradient
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledLevenbergMarquardtDirection (residualJacobianMatrix r) r D μ x =
      -Matrix.toEuclideanLin
        ((gaussNewtonNormalMatrix r x + μ • D x)⁻¹)
        (g[r](x)) := by
  rw [LevenbergMarquardt.scaledDirection_eq, gaussNewtonNormalMatrix_eq]
  congr 1
  rw [← Matrix.toEuclideanLin_mul_apply]
  simp [leastSquaresGradient, Matrix.regularizedNormal_eq]

/-- For a positive definite regularized normal matrix, the scaled Levenberg–Marquardt
direction has nonpositive inner product with the least-squares gradient. -/
private theorem inner_gradient_scaledDirection_nonpos
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hPosDef : (gaussNewtonNormalMatrix r x + μ • D x).PosDef) :
    inner ℝ (g[r](x))
      (scaledLevenbergMarquardtDirection (residualJacobianMatrix r) r D μ x) ≤ 0 := by
  rw [scaledDirection_eq_neg_inv_apply_gradient]
  by_cases hgx : g[r](x) = 0
  · simp [hgx]
  · have hgx' : (g[r](x)).ofLp ≠ 0 := by simpa using hgx
    have hquad :
        0 <
          dotProduct (g[r](x)).ofLp
            (((gaussNewtonNormalMatrix r x + μ • D x)⁻¹).mulVec
              (g[r](x)).ofLp) := by
      simpa [Matrix.regularizedNormal_eq, gaussNewtonNormalMatrix_eq] using
        hPosDef.inv.dotProduct_mulVec_pos hgx'
    have hInner :
        inner ℝ (g[r](x))
          (-Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r x + μ • D x)⁻¹)
            (g[r](x))) <
          0 := by
      calc
        inner ℝ (g[r](x))
            (-Matrix.toEuclideanLin
              ((gaussNewtonNormalMatrix r x + μ • D x)⁻¹)
              (g[r](x)))
            =
              -dotProduct (g[r](x)).ofLp
                (((gaussNewtonNormalMatrix r x + μ • D x)⁻¹).mulVec
                  (g[r](x)).ofLp) := by
                    rw [inner_neg_right, Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
      _ < 0 := by
        exact neg_neg_of_pos hquad
    exact hInner.le

/-- Along a convergent subsequence of iterates and regularized normal matrices, the
scaled directions tend to `-P⁻¹ g(xStar)` if the residual is `C¹` at the iterate
limit `xStar` and the matrix limit `P` is positive definite. -/
private theorem scaledDirectionSubseqTendsto
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ) (φ : ℕ → ℕ)
    {xStar : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hr : ContDiffAt ℝ 1 r xStar)
    (hP : P.PosDef)
    (hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)) :
    Tendsto
      (fun i : ℕ ↦
        scaledLevenbergMarquardtDirection
          (residualJacobianMatrix r) r D (μ (φ i)) (x (φ i)))
      atTop
      (nhds (-Matrix.toEuclideanLin P⁻¹ (g[r](xStar)))) := by
  have hGrad :
      Tendsto (fun i : ℕ ↦ g[r](x (φ i))) atTop (nhds (g[r](xStar))) :=
    hr.continuousAt_leastSquaresGradient.tendsto.comp hxStar
  have hdet_ne : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit).ne_zero
  have hInvCont : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) P := by
    -- Positive definiteness gives invertibility, so matrix inversion is continuous at `P`.
    refine continuousAt_matrix_inv P ?_
    simpa [Ring.inverse] using (continuousAt_inv₀ (x := P.det) hdet_ne)
  have hInv :
      Tendsto
        (fun i : ℕ ↦
          (gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))⁻¹)
        atTop (nhds P⁻¹) :=
    hInvCont.tendsto.comp hP_lim
  have hGradCoord :
      Tendsto
        (fun i : ℕ ↦ (g[r](x (φ i))).ofLp)
        atTop
        (nhds (g[r](xStar)).ofLp) := by
    -- Pass the Euclidean gradient limit through the coordinate chart once.
    change Tendsto (WithLp.ofLp ∘ fun i : ℕ ↦ g[r](x (φ i))) atTop (nhds (g[r](xStar)).ofLp)
    exact
      ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).tendsto _).comp hGrad
  have hCoord :
      Tendsto
        (fun i : ℕ ↦
          -((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))⁻¹).mulVec
            ((g[r](x (φ i))).ofLp))
        atTop
        (nhds (-(P⁻¹).mulVec (g[r](xStar)).ofLp)) := by
    -- Compare the varying inverse matrices and gradient vectors at the raw coordinate level.
    exact
      ((Continuous.matrix_mulVec continuous_fst continuous_snd).neg.continuousAt.tendsto).comp
        (hInv.prodMk_nhds hGradCoord)
  have hExplicit :
      Tendsto
        (fun i : ℕ ↦
          -Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))⁻¹)
            (g[r](x (φ i))))
        atTop
        (nhds (-Matrix.toEuclideanLin P⁻¹ (g[r](xStar)))) := by
    -- Transfer the coordinatewise convergence back to the Euclidean-point notation.
    have hToLp :
        Tendsto
          (fun i : ℕ ↦
            WithLp.toLp 2
              (-((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))⁻¹).mulVec
                ((g[r](x (φ i))).ofLp)))
          atTop
          (nhds (WithLp.toLp 2 (-(P⁻¹).mulVec (g[r](xStar)).ofLp))) :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).tendsto _).comp hCoord
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hToLp
  have hEq :
      (fun i : ℕ ↦
        scaledLevenbergMarquardtDirection
          (residualJacobianMatrix r) r D (μ (φ i)) (x (φ i))) =ᶠ[atTop]
        (fun i : ℕ ↦
          -Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))⁻¹)
            (g[r](x (φ i)))) :=
    Filter.Eventually.of_forall fun i : ℕ ↦
      scaledDirection_eq_neg_inv_apply_gradient
        (r := r) (D := D) (μ := μ (φ i)) (x := x (φ i))
  exact Tendsto.congr' hEq.symm hExplicit

/-- The least-squares gradient vanishes at the limit
of a strictly indexed convergent subsequence of a scaled Levenberg–Marquardt Armijo
run if the corresponding regularized normal matrices converge to a positive definite
matrix, the residual is `C¹` at the limit, and the residual is differentiable at every
iterate. -/
theorem leastSquaresGradient_eq_zero
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (run :
      LevenbergMarquardt.ArmijoRun
        (nonlinearLeastSquaresObjective r) (leastSquaresGradient r)
        (residualJacobianMatrix r) r D x μ α mIndex)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hr : ContDiffAt ℝ 1 r xStar)
    (_hJacobian_run : ∀ k : ℕ, DifferentiableAt ℝ r (x k))
    (hP : P.PosDef)
    (hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)) :
    leastSquaresGradient r xStar = 0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := nonlinearLeastSquaresObjective r
  let s : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
    scaledLevenbergMarquardtDirection
      (residualJacobianMatrix r) r D (μ (φ i)) (x (φ i))
  have hStepMonotone :
      ∀ k : ℕ, f (x (k + 1)) ≤ f (x k) := by
    intro k
    have hAccepts := run.acceptsAtExponent k
    rw [armijoAcceptsAtExponent_iff] at hAccepts
    have hParams := run.armijoParameters k
    have hInnerNonpos :
        inner ℝ (g[r](x k))
          (scaledLevenbergMarquardtDirection
            (residualJacobianMatrix r) r D (μ k) (x k)) ≤ 0 := by
      exact
        inner_gradient_scaledDirection_nonpos
          (r := r) (D := D) (μ := μ k) (x := x k) (run.normalMatrix_posDef k)
    have hCorrectionNonpos :
        run.σ * (run.β ^ mIndex k) * 1 *
            inner ℝ (g[r](x k))
              (scaledLevenbergMarquardtDirection
                (residualJacobianMatrix r) r D (μ k) (x k)) ≤
          0 := by
      have hBetaNonneg : 0 ≤ run.β ^ mIndex k := le_of_lt (pow_pos hParams.beta_pos _)
      have hSigmaNonneg : 0 ≤ run.σ := le_of_lt hParams.rho_pos
      have hProdNonneg : 0 ≤ run.σ * (run.β ^ mIndex k) * 1 := by
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hProdNonneg hInnerNonpos
    have hUpdate :
        f (x (k + 1)) =
          f (x k + ((run.β ^ mIndex k) * 1) •
            scaledLevenbergMarquardtDirection
              (residualJacobianMatrix r) r D (μ k) (x k)) := by
      -- The stored update uses `α k = β^(m_k)` and the Armijo owner has `τ = 1`.
      simpa [run.step_length k, one_mul] using congrArg f (run.update_eq k)
    have hAccepts' :
        f (x (k + 1)) ≤
          f (x k) +
            run.σ * (run.β ^ mIndex k) * 1 *
              inner ℝ (g[r](x k))
                (scaledLevenbergMarquardtDirection
                  (residualJacobianMatrix r) r D (μ k) (x k)) := by
      simpa [hUpdate, one_mul, mul_assoc, mul_left_comm, mul_comm] using hAccepts
    linarith
  by_contra hgStar
  let gStar : EuclideanSpace ℝ (Fin n) := g[r](xStar)
  let sStar : EuclideanSpace ℝ (Fin n) := -Matrix.toEuclideanLin P⁻¹ gStar
  have hParams := run.armijoParameters 0
  have hObjectiveDiffAtStar :
      DifferentiableAt ℝ f xStar := by
    have hResidualDiff : DifferentiableAt ℝ r xStar := hr.differentiableAt (by norm_num)
    have hf : f = fun y ↦ ((1 : ℝ) / 2) * ‖r y‖ ^ (2 : ℕ) :=
      funext (nonlinearLeastSquaresObjective_eq_half_norm_sq r)
    rw [hf]
    exact (DifferentiableAt.norm_sq ℝ hResidualDiff).const_mul ((1 : ℝ) / 2)
  have hObjectiveContAtStar : ContinuousAt f xStar := hObjectiveDiffAtStar.continuousAt
  have hGradientEqStar : gradient f xStar = gStar :=
    gradient_nonlinearLeastSquaresObjective r xStar (hr.differentiableAt (by norm_num))
  have hGradAtStar : HasGradientAt f gStar xStar := by
    -- Reuse differentiability of the objective and rewrite the gradient through `gStar`.
    simpa only [hGradientEqStar] using hObjectiveDiffAtStar.hasGradientAt
  have hGradientTendsto :
      Tendsto (fun i : ℕ ↦ g[r](x (φ i))) atTop (nhds gStar) :=
    hr.continuousAt_leastSquaresGradient.tendsto.comp hxStar
  have hDirectionTendsto :
      Tendsto (fun i : ℕ ↦ s i) atTop (nhds sStar) := by
    -- Package the inverse-matrix and gradient transports before entering the Armijo scalar route.
    simpa only [s, sStar] using
      scaledDirectionSubseqTendsto
        (r := r) (D := D) (x := x) (μ := μ) (φ := φ)
        (hxStar := hxStar) (hr := hr) (hP := hP) (hP_lim := hP_lim)
  have hgStar_ne : gStar ≠ 0 := by
    simpa [gStar] using hgStar
  have hgStar_ne' : gStar.ofLp ≠ 0 := by
    simpa [gStar] using hgStar_ne
  have hDescent :
      inner ℝ gStar sStar < 0 := by
    -- Positive definiteness of `P⁻¹` turns the limiting search direction into a strict descent
    -- direction whenever `gStar ≠ 0`.
    have hquad :
        0 < dotProduct gStar.ofLp ((P⁻¹).mulVec gStar.ofLp) := by
      simpa [gStar] using hP.inv.dotProduct_mulVec_pos hgStar_ne'
    calc
      inner ℝ gStar sStar
          = -dotProduct gStar.ofLp ((P⁻¹).mulVec gStar.ofLp) := by
              show inner ℝ gStar (-Matrix.toEuclideanLin P⁻¹ gStar) =
                -dotProduct gStar.ofLp ((P⁻¹).mulVec gStar.ofLp)
              rw [inner_neg_right, Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
      _ < 0 := by
        exact neg_neg_of_pos hquad
  let ψ : ℝ → ℝ :=
    LineSearch.profile f xStar sStar -
      fun t ↦ f xStar + t * (run.σ * inner ℝ gStar sStar)
  have hLineDeriv :
      HasDerivAt (LineSearch.profile f xStar sStar) (inner ℝ gStar sStar) 0 := by
    have hRay :
        HasDerivAt (fun t : ℝ ↦ xStar + t • sStar) sStar 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const sStar).const_add xStar
    have hGradAtZero : HasGradientAt f gStar (xStar + (0 : ℝ) • sStar) := by
      simpa [zero_smul] using hGradAtStar
    -- Differentiate the one-dimensional profile through the gradient witness at the limit point.
    change HasDerivAt (f ∘ fun t : ℝ ↦ xStar + t • sStar) (inner ℝ gStar sStar) 0
    simpa [InnerProductSpace.toDual_apply_apply] using
      hGradAtZero.hasFDerivAt.comp_hasDerivAt 0 hRay
  have hAffineDeriv :
      HasDerivAt (fun t : ℝ ↦ f xStar + t * (run.σ * inner ℝ gStar sStar))
        (run.σ * inner ℝ gStar sStar) 0 := by
    -- The Armijo comparison line is affine, so its slope is immediate.
    simpa using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (run.σ * inner ℝ gStar sStar)).const_add (f xStar))
  have hψ :
      HasDerivAt ψ ((1 - run.σ) * inner ℝ gStar sStar) 0 := by
    have hSlope :
        inner ℝ gStar sStar - run.σ * inner ℝ gStar sStar =
          (1 - run.σ) * inner ℝ gStar sStar := by
      ring
    -- Subtract the affine comparison line from the line-search profile and normalize the slope.
    simpa [ψ, hSlope] using hLineDeriv.sub hAffineDeriv
  have hψ_neg : ((1 - run.σ) * inner ℝ gStar sStar) < 0 := by
    have hSigmaLtOne : run.σ < 1 := by linarith [hParams.rho_lt_half]
    nlinarith [hDescent]
  have hψ_zero : ψ 0 = 0 := by
    simp [ψ, LineSearch.profile_zero]
  obtain ⟨δ, hδ_pos, hδ_neg⟩ :=
    exists_posInterval_lt_zero_of_hasDerivAt_neg_zero hψ hψ_neg hψ_zero
  have hPowTendsto :
      Tendsto (fun m : ℕ ↦ run.β ^ m) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hParams.beta_pos) hParams.beta_lt_one
  have hShiftContDiffNearZero :
      ∀ᶠ t : ℝ in nhds (0 : ℝ), ContDiffAt ℝ 1 r (xStar + t • sStar) := by
    have hLineCont :
        ContinuousAt (fun t : ℝ ↦ xStar + t • sStar) 0 := by
      simpa [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const sStar).const_add xStar).continuousAt
    have hContDiffAtZero :
        ∀ᶠ y : EuclideanSpace ℝ (Fin n) in nhds (xStar + (0 : ℝ) • sStar), ContDiffAt ℝ 1 r y := by
      simpa [zero_smul] using hr.eventually (by simp)
    exact hLineCont.tendsto.eventually hContDiffAtZero
  have hShiftContDiffPow :
      ∀ᶠ m : ℕ in atTop, ContDiffAt ℝ 1 r (xStar + run.β ^ m • sStar) := by
    exact hPowTendsto.eventually hShiftContDiffNearZero
  have hPowSmall :
      ∀ᶠ m : ℕ in atTop, run.β ^ m < δ := by
    exact hPowTendsto.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨mStar, hmSmall, hmShiftContDiff⟩ := (hPowSmall.and hShiftContDiffPow).exists
  have hPowPos : 0 < run.β ^ mStar := pow_pos hParams.beta_pos _
  have hTrialStrict :
      f (xStar + (run.β ^ mStar) • sStar) <
        f xStar + run.σ * (run.β ^ mStar) * inner ℝ gStar sStar := by
    -- The derivative argument gives a strict Armijo decrease at one fixed exponent `mStar`.
    have hψm : ψ (run.β ^ mStar) < 0 := hδ_neg (run.β ^ mStar) hPowPos hmSmall
    simpa [ψ, LineSearch.profile_apply, sub_neg, mul_assoc, mul_left_comm, mul_comm] using hψm
  have hObjectiveContAtShift :
      ContinuousAt f (xStar + (run.β ^ mStar) • sStar) := by
    have hf : f = fun y ↦ ((1 : ℝ) / 2) * ‖r y‖ ^ (2 : ℕ) :=
      funext (nonlinearLeastSquaresObjective_eq_half_norm_sq r)
    rw [hf]
    exact (hmShiftContDiff.continuousAt.norm.pow 2).const_mul ((1 : ℝ) / 2)
  have hObjectiveSubseq :
      Tendsto (fun i : ℕ ↦ f (x (φ i))) atTop (nhds (f xStar)) :=
    hObjectiveContAtStar.tendsto.comp hxStar
  have hShiftObjectiveSubseq :
      Tendsto
        (fun i : ℕ ↦ f (x (φ i) + (run.β ^ mStar) • s i))
        atTop
        (nhds (f (xStar + (run.β ^ mStar) • sStar))) := by
    have hShiftPoints :
        Tendsto
          (fun i : ℕ ↦ x (φ i) + (run.β ^ mStar) • s i)
          atTop
          (nhds (xStar + (run.β ^ mStar) • sStar)) := by
      exact hxStar.add (hDirectionTendsto.const_smul (run.β ^ mStar))
    exact hObjectiveContAtShift.tendsto.comp hShiftPoints
  have hInnerSubseq :
      Tendsto
        (fun i : ℕ ↦ inner ℝ (g[r](x (φ i))) (s i))
        atTop
        (nhds (inner ℝ gStar sStar)) := by
    -- The gradient and direction limits give the limiting directional derivative term.
    exact
      continuous_inner.continuousAt.tendsto.comp
        (hGradientTendsto.prodMk_nhds hDirectionTendsto)
  have hGapSubseq :
      Tendsto
        (fun i : ℕ ↦
          f (x (φ i) + (run.β ^ mStar) • s i) -
            (f (x (φ i)) +
              run.σ * (run.β ^ mStar) * inner ℝ (g[r](x (φ i))) (s i)))
        atTop
        (nhds
          (f (xStar + (run.β ^ mStar) • sStar) -
            (f xStar + run.σ * (run.β ^ mStar) * inner ℝ gStar sStar))) := by
    -- Transport the fixed-exponent Armijo gap to the subsequence and subtract the limit terms.
    exact
      hShiftObjectiveSubseq.sub
        (hObjectiveSubseq.add
          (hInnerSubseq.const_mul (run.σ * (run.β ^ mStar))))
  have hGapEventuallyNeg :
      ∀ᶠ i : ℕ in atTop,
        f (x (φ i) + (run.β ^ mStar) • s i) -
            (f (x (φ i)) +
              run.σ * (run.β ^ mStar) * inner ℝ (g[r](x (φ i))) (s i)) < 0 := by
    have hGapLimitNeg :
        f (xStar + (run.β ^ mStar) • sStar) -
            (f xStar + run.σ * (run.β ^ mStar) * inner ℝ gStar sStar) < 0 := by
      linarith
    exact hGapSubseq.eventually (Iio_mem_nhds hGapLimitNeg)
  have hAcceptsEventually :
      ∀ᶠ i : ℕ in atTop,
        armijoAcceptsAtExponent
          f (x (φ i)) (s i) (g[r](x (φ i))) run.β run.σ 1 mStar := by
    -- The strict gap at the limit point persists along the subsequence by continuity.
    filter_upwards [hGapEventuallyNeg] with i hi
    rw [armijoAcceptsAtExponent_iff]
    have hi' :
        f (x (φ i) + ((run.β ^ mStar) * 1) • s i) <
          f (x (φ i)) +
            run.σ * (run.β ^ mStar) * 1 * inner ℝ (g[r](x (φ i))) (s i) := by
      simpa [one_mul] using hi
    linarith
  have hFrozenIndexBound :
      ∀ᶠ i : ℕ in atTop, mIndex (φ i) ≤ mStar := by
    -- Least acceptance of `mIndex (φ i)` forces it below the fixed accepted exponent `mStar`.
    filter_upwards [hAcceptsEventually] with i hi
    exact (run.armijoIndex (φ i)).le_of_accepts hi
  have hFrozenArmijo :
      ∀ᶠ i : ℕ in atTop,
        f (x (φ i + 1)) ≤
          f (x (φ i)) +
            run.σ * (run.β ^ mStar) * 1 * inner ℝ (g[r](x (φ i))) (s i) := by
    -- Compare the actual accepted exponent with the fixed one using the nonpositive descent
    -- pairing along the subsequence.
    filter_upwards [hFrozenIndexBound] with i hiBound
    have hAccepts := run.acceptsAtExponent (φ i)
    rw [armijoAcceptsAtExponent_iff] at hAccepts
    have hUpdate :
        f (x (φ i + 1)) =
          f (x (φ i) + ((run.β ^ mIndex (φ i)) * 1) • s i) := by
      simpa [s, run.step_length (φ i), one_mul] using congrArg f (run.update_eq (φ i))
    have hAcceptsStep :
        f (x (φ i + 1)) ≤
          f (x (φ i)) +
            run.σ * (run.β ^ mIndex (φ i)) * 1 *
              inner ℝ (g[r](x (φ i))) (s i) := by
      simpa [hUpdate, s, one_mul, mul_assoc, mul_left_comm, mul_comm] using hAccepts
    have hInnerNonpos :
        inner ℝ (g[r](x (φ i))) (s i) ≤ 0 := by
      simpa [s] using
        inner_gradient_scaledDirection_nonpos
          (r := r) (D := D) (μ := μ (φ i)) (x := x (φ i))
          (run.normalMatrix_posDef (φ i))
    have hPowLe :
        run.β ^ mStar ≤ run.β ^ mIndex (φ i) :=
      (pow_right_strictAnti₀ hParams.beta_pos hParams.beta_lt_one).le_iff_ge.2 hiBound
    have hFrozenCorrection :
        run.σ * (run.β ^ mIndex (φ i)) * 1 *
            inner ℝ (g[r](x (φ i))) (s i) ≤
          run.σ * (run.β ^ mStar) * 1 *
            inner ℝ (g[r](x (φ i))) (s i) := by
      have hScaledNonpos :
          run.σ * inner ℝ (g[r](x (φ i))) (s i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hParams.rho_pos) hInnerNonpos
      nlinarith
    linarith
  have hSuccessorObjectiveSubseq :
      Tendsto (fun i : ℕ ↦ f (x (φ i + 1))) atTop (nhds (f xStar)) := by
    have hObjectiveAntitone : Antitone (fun k : ℕ ↦ f (x k)) :=
      antitone_nat_of_succ_le hStepMonotone
    have hObjectiveTendsto : Tendsto (fun k : ℕ ↦ f (x k)) atTop (nhds (f xStar)) :=
      (tendsto_iff_tendsto_subseq_of_antitone hObjectiveAntitone hφ.tendsto_atTop).2
        hObjectiveSubseq
    exact hObjectiveTendsto.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hRightHandSide :
      Tendsto
        (fun i : ℕ ↦
          f (x (φ i)) +
            run.σ * (run.β ^ mStar) * 1 * inner ℝ (g[r](x (φ i))) (s i))
        atTop
        (nhds (f xStar + run.σ * (run.β ^ mStar) * 1 * inner ℝ gStar sStar)) := by
    exact hObjectiveSubseq.add ((hInnerSubseq.const_mul (run.σ * (run.β ^ mStar) * 1)))
  have hLimitLe :
      f xStar ≤ f xStar + run.σ * (run.β ^ mStar) * 1 * inner ℝ gStar sStar :=
    le_of_tendsto_of_tendsto hSuccessorObjectiveSubseq hRightHandSide hFrozenArmijo
  have hStrictUpper :
      f xStar + run.σ * (run.β ^ mStar) * 1 * inner ℝ gStar sStar < f xStar := by
    have hScalePos : 0 < run.σ * (run.β ^ mStar) * 1 := by
      nlinarith [hParams.rho_pos, hPowPos]
    have hCorrectionNeg :
        run.σ * (run.β ^ mStar) * 1 * inner ℝ gStar sStar < 0 :=
      mul_neg_of_pos_of_neg hScalePos hDescent
    linarith
  linarith

/-- The half-squared residual norm has a critical point at the limit
of a strictly indexed convergent subsequence of a scaled Levenberg–Marquardt Armijo
run if the corresponding regularized normal matrices converge to a positive definite
matrix, the residual is `C¹` at the limit, and the residual is differentiable at every
iterate. -/
theorem isCriticalPoint
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (run :
      LevenbergMarquardt.ArmijoRun
        (nonlinearLeastSquaresObjective r) (leastSquaresGradient r)
        (residualJacobianMatrix r) r D x μ α mIndex)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hr : ContDiffAt ℝ 1 r xStar)
    (hJacobian_run : ∀ k : ℕ, DifferentiableAt ℝ r (x k))
    (hP : P.PosDef)
    (hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)) :
    ReasLib.IsCriticalPoint ℝ (nonlinearLeastSquaresObjective r) xStar := by
  have hResidualDiff : DifferentiableAt ℝ r xStar := hr.differentiableAt (by norm_num)
  apply (ReasLib.isCriticalPoint_iff_gradient_eq_zero _ _).2
  refine ⟨?_, ?_⟩
  · rw [gradient_nonlinearLeastSquaresObjective r xStar hResidualDiff]
    exact run.leastSquaresGradient_eq_zero hφ hxStar hr hJacobian_run hP hP_lim
  · have hf : nonlinearLeastSquaresObjective r = fun y ↦ ((1 : ℝ) / 2) * ‖r y‖ ^ (2 : ℕ) :=
      funext (nonlinearLeastSquaresObjective_eq_half_norm_sq r)
    rw [hf]
    exact (DifferentiableAt.norm_sq ℝ hResidualDiff).const_mul ((1 : ℝ) / 2)

/-- The gradient of the half-squared residual norm vanishes at the limit
of a strictly indexed convergent subsequence of a scaled Levenberg–Marquardt Armijo
run if the corresponding regularized normal matrices converge to a positive definite
matrix, the residual is `C¹` at the limit, and the residual is differentiable at every
iterate. -/
theorem objectiveGradient_eq_zero
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (run :
      LevenbergMarquardt.ArmijoRun
        (nonlinearLeastSquaresObjective r) (leastSquaresGradient r)
        (residualJacobianMatrix r) r D x μ α mIndex)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hr : ContDiffAt ℝ 1 r xStar)
    (hJacobian_run : ∀ k : ℕ, DifferentiableAt ℝ r (x k))
    (hP : P.PosDef)
    (hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)) :
    gradient (nonlinearLeastSquaresObjective r) xStar = 0 := by
  exact (run.isCriticalPoint hφ hxStar hr hJacobian_run hP hP_lim).gradient_eq_zero

end LevenbergMarquardt.ArmijoRun
