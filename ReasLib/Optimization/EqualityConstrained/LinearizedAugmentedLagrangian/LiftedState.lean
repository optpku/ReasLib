/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Run

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Optimization.EqualityConstrained.KKT
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifted states and energy for LALM

The lifted Hilbert space pairs the primal point and multiplier with the
preceding primal step. The lifted energy adds a weighted squared step norm
to the augmented Lagrangian. On the lifted regularity region its gradient
has three components: stationarity at the penalty-shifted multiplier, the
constraint value, and the scaled preceding step.

Convergence of the lifted iterates to a state with zero step implies
convergence of the point and multiplier sequences by continuous projection.
-/

public section

open Filter Topology
open scoped InnerProductSpace LALM

namespace LALM

variable {n m : ℕ}

/-- The Hilbert space of a primal point, multiplier, and preceding primal step
used in the Kurdyka--Łojasiewicz analysis of LALM. -/
abbrev LiftedState (n m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))

/-- Assemble a primal point, multiplier, and preceding step into a lifted LALM
state. -/
@[expose] def liftedState (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n)) : LiftedState n m :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (multiplier, step))

/-- The primal-point coordinate of a lifted state assembled by `liftedState`. -/
@[simp] theorem liftedState_point (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (step : EuclideanSpace ℝ (Fin n)) :
    (liftedState x multiplier step).fst = x := rfl

/-- The multiplier coordinate of a lifted state assembled by `liftedState`. -/
@[simp] theorem liftedState_multiplier (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (step : EuclideanSpace ℝ (Fin n)) :
    (liftedState x multiplier step).snd.fst = multiplier := rfl

/-- The preceding-step coordinate of a lifted state assembled by `liftedState`. -/
@[simp] theorem liftedState_step (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (step : EuclideanSpace ℝ (Fin n)) :
    (liftedState x multiplier step).snd.snd = step := rfl

/-- The lifted LALM energy is the augmented Lagrangian plus the quadratic
correction in the preceding primal step. -/
@[expose] noncomputable def liftedEnergy
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) : LiftedState n m → ℝ :=
  fun u ↦ ℒ[f, c; ρ](u.fst, u.snd.fst) + (β / 4) * ‖u.snd.snd‖ ^ 2

/-- At an assembled lifted state, the energy is the augmented Lagrangian at the point
and multiplier plus `β / 4` times the squared norm of the preceding primal step. -/
@[simp] theorem liftedEnergy_liftedState
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x step : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    liftedEnergy f c ρ β (liftedState x multiplier step) =
      ℒ[f, c; ρ](x, multiplier) + (β / 4) * ‖step‖ ^ 2 := rfl

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Lifted states whose primal coordinate lies in the
regularity region. -/
@[expose] def liftedRegularityRegion (h : EqualityConstrained.Regularity f c) :
    Set (LiftedState n m) :=
  {u | u.fst ∈ h.region}

/-- The lifted regularity region is open. -/
theorem isOpen_liftedRegularityRegion
    (h : EqualityConstrained.Regularity f c) :
    IsOpen (liftedRegularityRegion h) := by
  exact h.isOpen_region.preimage (WithLp.continuous_fst 2 _ _)

/-- The lifted energy is continuous wherever its
primal coordinate lies in the regularity region. -/
theorem continuousOn_liftedEnergy
    (h : EqualityConstrained.Regularity f c) (rho beta : ℝ) :
    ContinuousOn (liftedEnergy f c rho beta) (liftedRegularityRegion h) := by
  intro u hu
  change u.fst ∈ h.region at hu
  have hObjective : ContinuousAt f u.fst := h.continuousAt_objective hu
  have hConstraint : ContinuousAt c u.fst := h.continuousAt_constraint hu
  apply ContinuousAt.continuousWithinAt
  unfold liftedEnergy augmentedLagrangian
  fun_prop

/-- The gradient of the lifted energy separates into
stationarity, feasibility, and the quadratic preceding-step correction. -/
theorem hasGradientAt_liftedEnergy_liftedState
    (h : EqualityConstrained.Regularity f c) (rho beta : ℝ)
    (x step : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (hx : x ∈ h.region) :
    HasGradientAt (liftedEnergy f c rho beta)
      (liftedState (KKT.stationarity f c x (multiplier + rho • c x))
        (c x) ((beta / 2) • step))
      (liftedState x multiplier step) := by
  let pointMap : LiftedState n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    WithLp.fstL 2 ℝ _ _
  let remainderMap : LiftedState n m →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    WithLp.sndL 2 ℝ _ _
  let multiplierMap : LiftedState n m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.fstL 2 ℝ _ _).comp remainderMap
  let stepMap : LiftedState n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.sndL 2 ℝ _ _).comp remainderMap
  have hPoint : HasFDerivAt (fun u : LiftedState n m ↦ u.fst) pointMap
      (liftedState x multiplier step) := by
    refine pointMap.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards with u
    simp only [pointMap, WithLp.fstL_apply]
  have hMultiplier : HasFDerivAt (fun u : LiftedState n m ↦ u.snd.fst) multiplierMap
      (liftedState x multiplier step) := by
    refine multiplierMap.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards with u
    simp only [multiplierMap, remainderMap, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply]
  have hStep : HasFDerivAt (fun u : LiftedState n m ↦ u.snd.snd) stepMap
      (liftedState x multiplier step) := by
    refine stepMap.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards with u
    simp only [stepMap, remainderMap, ContinuousLinearMap.comp_apply,
      WithLp.sndL_apply]
  have hObjectiveAt : HasFDerivAt f (fderiv ℝ f x) x :=
    h.hasFDerivAt_objective hx
  have hConstraintAt : HasFDerivAt c (fderiv ℝ c x) x :=
    h.hasFDerivAt_constraint hx
  have hObjective := hObjectiveAt.comp (liftedState x multiplier step) hPoint
  have hConstraint := hConstraintAt.comp (liftedState x multiplier step) hPoint
  have hPairing := hMultiplier.inner ℝ hConstraint
  have hConstraintSquare := hConstraint.norm_sq
  have hStepSquare := hStep.norm_sq
  have hDerivative :=
    (hObjective.add hPairing).add (hConstraintSquare.const_mul (rho / 2)) |>.add
      (hStepSquare.const_mul (beta / 4))
  -- Identify the assembled Fréchet derivative with the Riesz dual of the
  -- three-coordinate gradient displayed in the statement.
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hDerivative.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards with u
    rfl
  · ext direction
    simp only [pointMap, remainderMap, multiplierMap, stepMap,
      liftedState_multiplier, Function.comp_apply, liftedState_point,
      liftedState_step, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      fderivInnerCLM_apply, smul_apply, coe_innerSL_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, KKT.stationarity_def,
      EqualityConstrained.constraintGradient_def,
      InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_fst, WithLp.ofLp_snd, map_add, map_smul]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_gradient_left,
      ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [starRingEnd_apply, star_trivial, inner_smul_left]
    rw [real_inner_comm direction.snd.fst (c x)]
    ring

/-- The norm of an assembled lifted state is bounded
by the sum of the norms of its three coordinates. -/
theorem norm_liftedState_le
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n)) :
    ‖liftedState x multiplier step‖ ≤ ‖x‖ + ‖multiplier‖ + ‖step‖ := by
  -- Compare squares using the exact nested `L²` product norm formula.
  apply (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).1
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [liftedState_point, liftedState_multiplier, liftedState_step]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg multiplier),
    mul_nonneg (norm_nonneg x) (norm_nonneg step),
    mul_nonneg (norm_nonneg multiplier) (norm_nonneg step)]

namespace Run

variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {ρ β : ℝ}

/-- The lifted iterate stores the current point and multiplier together with the
preceding primal step at index `k - 1`. At `k = 0`, natural-number subtraction
selects the step at index zero. -/
@[expose] def liftedIterate (run : Run f c ρ β x₀ multiplier₀) : ℕ → LiftedState n m :=
  fun k ↦ liftedState (run.point k) (run.multiplier k) (run.step (k - 1))

/-- A lifted iterate exposes its point, multiplier, and preceding-step
coordinates. -/
@[simp] theorem liftedIterate_apply (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    run.liftedIterate k =
      liftedState (run.point k) (run.multiplier k) (run.step (k - 1)) := rfl

/-- Convergence of lifted iterates to a state with zero step implies convergence
of the whole point--multiplier sequence to the same pair. -/
theorem tendsto_pair_of_tendsto_liftedIterate
    (run : Run f c ρ β x₀ multiplier₀)
    (xStar : EuclideanSpace ℝ (Fin n))
    (multiplierStar : EuclideanSpace ℝ (Fin m))
    (h_lifted : Tendsto run.liftedIterate atTop
      (𝓝 (liftedState xStar multiplierStar 0))) :
    Tendsto (fun k ↦ (run.point k, run.multiplier k)) atTop
      (𝓝 (xStar, multiplierStar)) := by
  -- Project the lifted convergence onto its point and multiplier coordinates.
  have hPoint : Tendsto (fun k ↦ run.point k) atTop (𝓝 xStar) := by
    have hProjection : Continuous (fun u : LiftedState n m ↦ u.fst) :=
      WithLp.continuous_fst 2 _ _
    have hProjected :=
      (hProjection.tendsto (liftedState xStar multiplierStar 0)).comp h_lifted
    exact hProjected.congr fun k ↦ by
      simp only [Function.comp_apply, liftedIterate_apply, liftedState_point]
  have hMultiplier : Tendsto (fun k ↦ run.multiplier k) atTop (𝓝 multiplierStar) := by
    have hProjection : Continuous (fun u : LiftedState n m ↦ u.snd.fst) :=
      (WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _)
    have hProjected :=
      (hProjection.tendsto (liftedState xStar multiplierStar 0)).comp h_lifted
    exact hProjected.congr fun k ↦ by
      simp only [Function.comp_apply, liftedIterate_apply, liftedState_multiplier]
  -- Reassemble the two coordinate limits in the product topology.
  exact hPoint.prodMk_nhds hMultiplier

end Run

end LALM

end
