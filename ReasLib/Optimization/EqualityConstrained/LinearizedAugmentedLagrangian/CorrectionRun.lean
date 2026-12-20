/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionParameters
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.LiftedState
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunConstruction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Deterministic corrected LALM runs

A run minimizes the quadratic base model, adds a second-order correction
to the trial point, and updates the multiplier using the constraint at the
corrected point. The damped normal equation characterizes the base step,
and admissible parameters give a unique run from the prescribed initial
data. Prefix admissibility requires both segments of each transition to
stay in the regularity region.

The lifted iterate includes the preceding base step, whose weighted squared
norm augments the Lagrangian in the Lyapunov potential. Convergence of the
lifted iterates to a state with zero step gives convergence of the primal
and multiplier iterates.
-/

public section

open Filter Topology
open scoped InnerProductSpace LALM

namespace LALM.Correction

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {ρ β : ℝ}

/-- A deterministic NR-LALM+SOC run, storing the base-model steps and the explicitly
corrected point and multiplier updates. -/
structure Run
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) where
  /-- The penalty parameter is positive. -/
  rho_pos : 0 < ρ
  /-- The proximal parameter is positive. -/
  beta_pos : 0 < β
  /-- The corrected primal iterates. -/
  point : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The classical multipliers evaluated at the corrected iterates. -/
  multiplier : ℕ → EuclideanSpace ℝ (Fin m)
  /-- The minimizers of the uncorrected quadratic step model. -/
  baseStep : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The point sequence starts at the prescribed initial point. -/
  point_zero : point 0 = x₀
  /-- The multiplier sequence starts at the prescribed initial multiplier. -/
  multiplier_zero : multiplier 0 = multiplier₀
  /-- Each base step globally minimizes the corresponding LALM model. -/
  minimizes_baseStep (k : ℕ) :
    IsMinOn (LALM.stepModel f c ρ β (point k) (multiplier k)) Set.univ (baseStep k)
  /-- The next point is the trial point plus the second-order correction. -/
  point_succ (k : ℕ) :
    point (k + 1) = nextPoint c (point k) (baseStep k)
  /-- The classical multiplier update is evaluated at the corrected point. -/
  multiplier_succ (k : ℕ) :
    multiplier (k + 1) = nextMultiplier c ρ (point k) (multiplier k) (baseStep k)

namespace Run

/-- A corrected finite prefix is admissible when both segments of every corrected
transition below its horizon, through the trial point, lie in the regularity region. -/
@[expose] def IsAdmissiblePrefix
    (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) (K : ℕ) : Prop :=
  ∀ k < K, IsAdmissible h (run.point k) (run.baseStep k)

/-- Corrected prefix admissibility is equivalent to the pointwise two-segment
condition at every index below the horizon. -/
theorem isAdmissiblePrefix_iff
    (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) (K : ℕ) :
    run.IsAdmissiblePrefix h K ↔
      ∀ k < K, IsAdmissible h (run.point k) (run.baseStep k) := by
  -- The public characterization is the defining pointwise predicate.
  rfl

/-- Minimization of the quadratic step model gives the damped normal equation
for the base step of a corrected run. -/
theorem baseStepOptimality
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    β • run.baseStep k + ρ •
        EqualityConstrained.constraintGradient c (run.point k)
          (fderiv ℝ c (run.point k) (run.baseStep k)) =
      -gradient f (run.point k) -
        EqualityConstrained.constraintGradient c (run.point k)
          (run.multiplier k + ρ • c (run.point k)) := by
  -- Cancel the corrected residual in the perturbed-stationarity identity.
  have hperturbed := perturbedMultiplierIdentity f c ρ β (run.point k)
    (run.multiplier k) (run.baseStep k) (run.minimizes_baseStep k)
  rw [nextMultiplier_def, error_def] at hperturbed
  simp only [map_add, map_sub, map_smul] at hperturbed ⊢
  linear_combination (norm := module) hperturbed

/-- Construct a corrected run from explicit sequences and certificates for all
initialization, minimization, and update laws. -/
def ofSequences
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (rho_pos : 0 < ρ) (beta_pos : 0 < β)
    (point : ℕ → EuclideanSpace ℝ (Fin n))
    (multiplier : ℕ → EuclideanSpace ℝ (Fin m))
    (baseStep : ℕ → EuclideanSpace ℝ (Fin n))
    (point_zero : point 0 = x₀) (multiplier_zero : multiplier 0 = multiplier₀)
    (minimizes_baseStep : ∀ k,
      IsMinOn (LALM.stepModel f c ρ β (point k) (multiplier k)) Set.univ (baseStep k))
    (point_succ : ∀ k, point (k + 1) = nextPoint c (point k) (baseStep k))
    (multiplier_succ : ∀ k,
      multiplier (k + 1) = nextMultiplier c ρ (point k) (multiplier k) (baseStep k)) :
    Run f c ρ β x₀ multiplier₀ :=
  { rho_pos
    beta_pos
    point
    multiplier
    baseStep
    point_zero
    multiplier_zero
    minimizes_baseStep
    point_succ
    multiplier_succ }

/-- A corrected run exposes its initialization and its model-minimization and
corrected-update laws. -/
theorem spec (run : Run f c ρ β x₀ multiplier₀) :
    (run.point 0 = x₀ ∧ run.multiplier 0 = multiplier₀) ∧
      ∀ k,
        IsMinOn (LALM.stepModel f c ρ β (run.point k) (run.multiplier k))
            Set.univ (run.baseStep k) ∧
          run.point (k + 1) = nextPoint c (run.point k) (run.baseStep k) ∧
          run.multiplier (k + 1) =
            nextMultiplier c ρ (run.point k) (run.multiplier k) (run.baseStep k) := by
  -- Package the initialization and transition fields in their public conjunction form.
  exact ⟨⟨run.point_zero, run.multiplier_zero⟩,
    fun k ↦ ⟨run.minimizes_baseStep k, run.point_succ k, run.multiplier_succ k⟩⟩

/-- The canonical corrected base step is the unique global minimizer of the underlying
NR-LALM quadratic model. -/
private noncomputable def canonicalBaseStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) : EuclideanSpace ℝ (Fin n) :=
  Classical.choose
    (LALM.Run.existsUniqueStepModelMinimizer f c rho beta x multiplier hrho hbeta).exists

/-- The canonical corrected base step globally minimizes the underlying quadratic model. -/
private lemma canonicalBaseStep_minimizes
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    IsMinOn (LALM.stepModel f c rho beta x multiplier) Set.univ
      (canonicalBaseStep f c rho beta x multiplier hrho hbeta) := by
  unfold canonicalBaseStep
  exact Classical.choose_spec
    (LALM.Run.existsUniqueStepModelMinimizer f c rho beta x multiplier hrho hbeta).exists

/-- A canonical corrected transition applies the unique base-model minimizer followed by
the second-order corrected point and multiplier updates. -/
private noncomputable def canonicalTransition
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (hrho : 0 < rho) (hbeta : 0 < beta)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let p := canonicalBaseStep f c rho beta state.1 state.2 hrho hbeta
  (nextPoint c state.1 p, nextMultiplier c rho state.1 state.2 p)

/-- Corrected deterministic runs with the same objective, constraint,
coefficients, and initial data are equal. -/
theorem eq (run₁ run₂ : Run f c ρ β x₀ multiplier₀) : run₁ = run₂ := by
  have hsequences (k : ℕ) :
      run₁.point k = run₂.point k ∧
        run₁.multiplier k = run₂.multiplier k ∧
          run₁.baseStep k = run₂.baseStep k := by
    induction k with
    | zero =>
        have hpoint : run₁.point 0 = run₂.point 0 :=
          run₁.point_zero.trans run₂.point_zero.symm
        have hmultiplier : run₁.multiplier 0 = run₂.multiplier 0 :=
          run₁.multiplier_zero.trans run₂.multiplier_zero.symm
        have hminimizes :
            IsMinOn (LALM.stepModel f c ρ β (run₂.point 0) (run₂.multiplier 0))
              Set.univ (run₁.baseStep 0) := by
          simpa only [hpoint, hmultiplier] using run₁.minimizes_baseStep 0
        have hbaseStep : run₁.baseStep 0 = run₂.baseStep 0 :=
          (LALM.Run.existsUniqueStepModelMinimizer f c ρ β
            (run₂.point 0) (run₂.multiplier 0) run₂.rho_pos run₂.beta_pos).unique
              hminimizes (run₂.minimizes_baseStep 0)
        exact ⟨hpoint, hmultiplier, hbaseStep⟩
    | succ k ih =>
        have hpoint : run₁.point (k + 1) = run₂.point (k + 1) := by
          calc
            run₁.point (k + 1) = nextPoint c (run₁.point k) (run₁.baseStep k) :=
              run₁.point_succ k
            _ = nextPoint c (run₂.point k) (run₂.baseStep k) := by
              rw [ih.1, ih.2.2]
            _ = run₂.point (k + 1) := (run₂.point_succ k).symm
        have hmultiplier :
            run₁.multiplier (k + 1) = run₂.multiplier (k + 1) := by
          calc
            run₁.multiplier (k + 1) =
                nextMultiplier c ρ (run₁.point k) (run₁.multiplier k)
                  (run₁.baseStep k) := run₁.multiplier_succ k
            _ = nextMultiplier c ρ (run₂.point k) (run₂.multiplier k)
                (run₂.baseStep k) := by
              rw [ih.1, ih.2.1, ih.2.2]
            _ = run₂.multiplier (k + 1) := (run₂.multiplier_succ k).symm
        have hminimizes :
            IsMinOn
              (LALM.stepModel f c ρ β (run₂.point (k + 1))
                (run₂.multiplier (k + 1))) Set.univ (run₁.baseStep (k + 1)) := by
          simpa only [hpoint, hmultiplier] using run₁.minimizes_baseStep (k + 1)
        have hbaseStep : run₁.baseStep (k + 1) = run₂.baseStep (k + 1) :=
          (LALM.Run.existsUniqueStepModelMinimizer f c ρ β
            (run₂.point (k + 1)) (run₂.multiplier (k + 1))
              run₂.rho_pos run₂.beta_pos).unique
                hminimizes (run₂.minimizes_baseStep (k + 1))
        exact ⟨hpoint, hmultiplier, hbaseStep⟩
  have hpoint : run₁.point = run₂.point :=
    funext fun k ↦ (hsequences k).1
  have hmultiplier : run₁.multiplier = run₂.multiplier :=
    funext fun k ↦ (hsequences k).2.1
  have hbaseStep : run₁.baseStep = run₂.baseStep :=
    funext fun k ↦ (hsequences k).2.2
  cases run₁
  cases run₂
  rw [Run.mk.injEq]
  exact ⟨hpoint, hmultiplier, hbaseStep⟩

/-- Admissible corrected parameters determine at least one infinite
deterministic NR-LALM+SOC run from the prescribed initial data. -/
theorem nonempty_of_parameters
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    Nonempty (Run f c params.rho params.beta x₀ multiplier₀) := by
  let hrho : (0 : ℝ) < params.rho := params.spec.1.2.2.1
  let hbeta : (0 : ℝ) < params.beta := params.spec.1.2.1
  let transition := canonicalTransition f c (params.rho : ℝ) (params.beta : ℝ)
    hrho hbeta
  let state : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun k ↦ transition^[k] (x₀, multiplier₀)
  let point : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (state k).1
  let multiplier : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (state k).2
  let baseStep : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    canonicalBaseStep f c params.rho params.beta (point k) (multiplier k) hrho hbeta
  have hstateZero : state 0 = (x₀, multiplier₀) := by
    simp only [state, Function.iterate_zero_apply]
  have hstateSucc (k : ℕ) : state (k + 1) = transition (state k) := by
    simp only [state, Function.iterate_succ_apply']
  refine ⟨Run.ofSequences f c params.rho params.beta x₀ multiplier₀
    hrho hbeta point multiplier baseStep ?_ ?_ ?_ ?_ ?_⟩
  · simpa only [point] using congrArg Prod.fst hstateZero
  · simpa only [multiplier] using congrArg Prod.snd hstateZero
  · intro k
    simpa only [baseStep] using canonicalBaseStep_minimizes f c
      (params.rho : ℝ) (params.beta : ℝ) (point k) (multiplier k) hrho hbeta
  · intro k
    have hnext := congrArg Prod.fst (hstateSucc k)
    simpa only [point, baseStep, transition, canonicalTransition] using hnext
  · intro k
    have hnext := congrArg Prod.snd (hstateSucc k)
    simpa only [point, multiplier, baseStep, transition, canonicalTransition] using hnext

/-- For admissible corrected parameters and fixed initial data, there exists
exactly one infinite deterministic NR-LALM+SOC run. -/
theorem existsUnique
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    ∃! run : Run f c params.rho params.beta x₀ multiplier₀,
      run.point 0 = x₀ := by
  obtain ⟨run⟩ := nonempty_of_parameters h params
  refine ⟨run, run.point_zero, ?_⟩
  intro other hother
  exact eq other run

/-- The second-order correction given by the adjoint-Gram inverse formula at a run index.
It has least norm among solutions of the adjoint equation when the trial point lies
in the regularity region. -/
noncomputable def correction (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  step c (run.point k) (run.baseStep k)

/-- The correction at a run index is obtained from the current point and base-model step. -/
theorem correction_apply (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    run.correction k = step c (run.point k) (run.baseStep k) := by
  -- Expose the correction attached to this transition.
  rfl

/-- The stored corrected multiplier transition is the
classical update evaluated at the next corrected point. -/
theorem multiplier_succ_eq_add (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    run.multiplier (k + 1) =
      run.multiplier k + ρ • c (run.point (k + 1)) := by
  -- Rewrite the owner update and identify its corrected point with the stored successor.
  rw [run.multiplier_succ, nextMultiplier_def, run.point_succ]

/-- The lifted corrected iterate stores the current point and multiplier together
with the preceding base-model step. -/
@[expose] def liftedIterate (run : Run f c ρ β x₀ multiplier₀) :
    ℕ → LiftedState n m :=
  fun k ↦ liftedState (run.point k) (run.multiplier k) (run.baseStep (k - 1))

/-- A lifted corrected iterate exposes its point, multiplier, and preceding base step. -/
theorem liftedIterate_apply (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    run.liftedIterate k =
      liftedState (run.point k) (run.multiplier k) (run.baseStep (k - 1)) := rfl

/-- Convergence of corrected lifted iterates to a state with zero base step
implies convergence of the whole point--multiplier sequence. -/
theorem pairTendsto_of_liftedTendsto
    (run : Run f c ρ β x₀ multiplier₀)
    (xStar : EuclideanSpace ℝ (Fin n))
    (multiplierStar : EuclideanSpace ℝ (Fin m))
    (h_lifted : Tendsto run.liftedIterate atTop
      (𝓝 (liftedState xStar multiplierStar 0))) :
    Tendsto (fun k ↦ (run.point k, run.multiplier k)) atTop
      (𝓝 (xStar, multiplierStar)) := by
  -- Project lifted convergence onto the primal coordinate.
  have hPoint : Tendsto (fun k ↦ run.point k) atTop (𝓝 xStar) := by
    have hProjection : Continuous (fun u : LiftedState n m ↦ u.fst) :=
      WithLp.continuous_fst 2 _ _
    have hProjected :=
      (hProjection.tendsto (liftedState xStar multiplierStar 0)).comp h_lifted
    exact hProjected.congr fun k ↦ by
      simp only [Function.comp_apply, liftedIterate_apply, liftedState_point]
  -- Project once more through the nested product to obtain the multiplier coordinate.
  have hMultiplier : Tendsto (fun k ↦ run.multiplier k) atTop (𝓝 multiplierStar) := by
    have hProjection : Continuous (fun u : LiftedState n m ↦ u.snd.fst) :=
      (WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _)
    have hProjected :=
      (hProjection.tendsto (liftedState xStar multiplierStar 0)).comp h_lifted
    exact hProjected.congr fun k ↦ by
      simp only [Function.comp_apply, liftedIterate_apply, liftedState_multiplier]
  -- Reassemble the two coordinate limits in the product topology.
  exact hPoint.prodMk_nhds hMultiplier

/-- The corrected deterministic Lyapunov value uses the corrected
multiplier--primal constant and the preceding base step. -/
noncomputable def lyapunov
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) : ℝ :=
  ℒ[f, c; params.rho](run.point k, run.multiplier k) +
    (multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound / params.rho) * ‖run.baseStep (k - 1)‖ ^ 2

/-- The corrected Lyapunov value is the current augmented Lagrangian plus the weighted
squared norm of the preceding base-model step. -/
theorem lyapunov_def
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) :
    run.lyapunov h params k =
      ℒ[f, c; params.rho](run.point k, run.multiplier k) +
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.baseStep (k - 1)‖ ^ 2 := by
  -- Expose the augmented-Lagrangian and preceding-base-step terms.
  rfl

end Run

end LALM.Correction

end
