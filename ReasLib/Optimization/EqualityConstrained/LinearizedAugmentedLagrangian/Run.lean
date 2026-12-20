/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Estimates
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian
public import ReasLib.Optimization.EqualityConstrained.Regularity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Deterministic fixed-penalty LALM runs

Each step minimizes the quadratic linearized model. The primal update
adds the step, and the multiplier update uses the constraint at the
new point. The minimizer is unique, so the update laws determine the
run from its initial data.

The model optimality equation gives a multiplier identity with a
constraint linearization remainder. On admissible segments, the norm of
this remainder is bounded by a constant times the squared step norm.
A run is admissible exactly when all its finite prefixes are admissible.
-/

public section

open scoped NNReal

namespace LALM

variable {n m : ℕ}

/-- A fixed-penalty linearized augmented Lagrangian run, storing its generated points, multipliers, and steps
together with the model-minimization and update laws. -/
structure Run
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) where
  /-- The penalty parameter is positive. -/
  rho_pos : 0 < ρ
  /-- The proximal parameter is positive. -/
  beta_pos : 0 < β
  /-- The generated primal points. -/
  point : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The generated multipliers. -/
  multiplier : ℕ → EuclideanSpace ℝ (Fin m)
  /-- The generated primal steps. -/
  step : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The point sequence starts at the specified initial point. -/
  point_zero : point 0 = x₀
  /-- The multiplier sequence starts at the specified initial multiplier. -/
  multiplier_zero : multiplier 0 = multiplier₀
  /-- Each stored step globally minimizes the corresponding quadratic model. -/
  minimizes_step (k : ℕ) :
    IsMinOn (stepModel f c ρ β (point k) (multiplier k)) Set.univ (step k)
  /-- The next point is obtained by adding the current step. -/
  point_succ (k : ℕ) : point (k + 1) = point k + step k
  /-- The next multiplier uses the constraint value at the updated point. -/
  multiplier_succ (k : ℕ) :
    multiplier (k + 1) = multiplier k + ρ • c (point (k + 1))

namespace Run

/-- Construct a run from explicit sequences and certificates for all defining laws. -/
def ofSequences
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (rho_pos : 0 < ρ) (beta_pos : 0 < β)
    (point : ℕ → EuclideanSpace ℝ (Fin n))
    (multiplier : ℕ → EuclideanSpace ℝ (Fin m))
    (step : ℕ → EuclideanSpace ℝ (Fin n))
    (point_zero : point 0 = x₀) (multiplier_zero : multiplier 0 = multiplier₀)
    (minimizes_step : ∀ k, IsMinOn (stepModel f c ρ β (point k) (multiplier k))
      Set.univ (step k))
    (point_succ : ∀ k, point (k + 1) = point k + step k)
    (multiplier_succ : ∀ k,
      multiplier (k + 1) = multiplier k + ρ • c (point (k + 1))) :
    Run f c ρ β x₀ multiplier₀ :=
  { rho_pos
    beta_pos
    point
    multiplier
    step
    point_zero
    multiplier_zero
    minimizes_step
    point_succ
    multiplier_succ }

/-- A run exposes the positivity, initialization, minimization, and update laws of
a fixed-penalty linearized augmented Lagrangian iteration. -/
theorem spec
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀) :
    (0 < ρ ∧ 0 < β) ∧
      (run.point 0 = x₀ ∧ run.multiplier 0 = multiplier₀) ∧
      ((∀ k, IsMinOn (stepModel f c ρ β (run.point k) (run.multiplier k))
          Set.univ (run.step k)) ∧
        (∀ k, run.point (k + 1) = run.point k + run.step k) ∧
        ∀ k, run.multiplier (k + 1) =
          run.multiplier k + ρ • c (run.point (k + 1))) :=
  ⟨⟨run.rho_pos, run.beta_pos⟩,
    ⟨run.point_zero, run.multiplier_zero⟩,
    ⟨run.minimizes_step, run.point_succ, run.multiplier_succ⟩⟩

/-- Reconstructing a run from all of its explicit sequences and defining laws returns
that run. -/
theorem ofSequences_spec
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀) :
    ofSequences f c ρ β x₀ multiplier₀ run.rho_pos run.beta_pos
      run.point run.multiplier run.step run.point_zero run.multiplier_zero
      run.minimizes_step run.point_succ run.multiplier_succ = run := by
  -- Structure eta reduces reconstruction to reflexivity after exposing the fields.
  cases run
  rfl

/-- Any global minimizer of a run's step model is its uniquely determined stored step. -/
theorem eq_step_of_minimizes
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀)
    (k : ℕ) (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (stepModel f c ρ β (run.point k) (run.multiplier k)) Set.univ p) :
    p = run.step k := by
  -- Both minimizers are stationary for the same strongly convex quadratic model.
  have hpzero := stepModelGradient_eq_zero_of_minimizes f c ρ β
    (run.point k) (run.multiplier k) p hp
  have hstepzero := stepModelGradient_eq_zero_of_minimizes f c ρ β
    (run.point k) (run.multiplier k) (run.step k) (run.minimizes_step k)
  have hpair := stepModelGradientPairing f c ρ β (run.point k)
    (run.multiplier k) p (run.step k)
  rw [hpzero, hstepzero, sub_self, inner_zero_left] at hpair
  have hpenaltyNonneg :
      0 ≤ ρ * ‖fderiv ℝ c (run.point k) (p - run.step k)‖ ^ 2 :=
    mul_nonneg run.rho_pos.le (sq_nonneg _)
  have hproximalNonneg : 0 ≤ β * ‖p - run.step k‖ ^ 2 :=
    mul_nonneg run.beta_pos.le (sq_nonneg _)
  have hproximalZero : β * ‖p - run.step k‖ ^ 2 = 0 := by
    linarith
  have hstepNormSq : ‖p - run.step k‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hproximalZero).resolve_left run.beta_pos.ne'
  -- Positivity of β forces the two stationary points to coincide.
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hstepNormSq))

/-- Fixed-penalty NR-LALM runs with the same functions, parameters, and initial data
are equal. -/
theorem eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run₁ run₂ : Run f c ρ β x₀ multiplier₀) : run₁ = run₂ := by
  -- Simultaneously propagate equality of points, multipliers, and minimizing steps.
  have hsequences (k : ℕ) :
      run₁.point k = run₂.point k ∧
        run₁.multiplier k = run₂.multiplier k ∧ run₁.step k = run₂.step k := by
    induction k with
    | zero =>
        have hpoint : run₁.point 0 = run₂.point 0 :=
          run₁.point_zero.trans run₂.point_zero.symm
        have hmultiplier : run₁.multiplier 0 = run₂.multiplier 0 :=
          run₁.multiplier_zero.trans run₂.multiplier_zero.symm
        have hminimizes :
            IsMinOn (stepModel f c ρ β (run₂.point 0) (run₂.multiplier 0)) Set.univ
              (run₁.step 0) := by
          simpa only [hpoint, hmultiplier] using run₁.minimizes_step 0
        have hstep : run₁.step 0 = run₂.step 0 :=
          run₂.eq_step_of_minimizes 0 (run₁.step 0) hminimizes
        exact ⟨hpoint, hmultiplier, hstep⟩
    | succ k ih =>
        have hpoint : run₁.point (k + 1) = run₂.point (k + 1) := by
          calc
            run₁.point (k + 1) = run₁.point k + run₁.step k := run₁.point_succ k
            _ = run₂.point k + run₂.step k := congrArg₂ (fun x y ↦ x + y) ih.1 ih.2.2
            _ = run₂.point (k + 1) := (run₂.point_succ k).symm
        have hmultiplier :
            run₁.multiplier (k + 1) = run₂.multiplier (k + 1) := by
          calc
            run₁.multiplier (k + 1) =
                run₁.multiplier k + ρ • c (run₁.point (k + 1)) :=
              run₁.multiplier_succ k
            _ = run₂.multiplier k + ρ • c (run₂.point (k + 1)) := by
              rw [ih.2.1, hpoint]
            _ = run₂.multiplier (k + 1) := (run₂.multiplier_succ k).symm
        have hminimizes :
            IsMinOn
              (stepModel f c ρ β (run₂.point (k + 1)) (run₂.multiplier (k + 1)))
              Set.univ (run₁.step (k + 1)) := by
          simpa only [hpoint, hmultiplier] using run₁.minimizes_step (k + 1)
        have hstep : run₁.step (k + 1) = run₂.step (k + 1) :=
          run₂.eq_step_of_minimizes (k + 1) (run₁.step (k + 1)) hminimizes
        exact ⟨hpoint, hmultiplier, hstep⟩
  have hpoint : run₁.point = run₂.point :=
    funext fun k ↦ (hsequences k).1
  have hmultiplier : run₁.multiplier = run₂.multiplier :=
    funext fun k ↦ (hsequences k).2.1
  have hstep : run₁.step = run₂.step :=
    funext fun k ↦ (hsequences k).2.2
  -- The remaining fields are propositions, so equality of the data fields closes the structure.
  cases run₁
  cases run₂
  rw [Run.mk.injEq]
  exact ⟨hpoint, hmultiplier, hstep⟩

/-- The stored minimizing step satisfies the first-order linear equation for the quadratic model. -/
theorem optimality
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    β • run.step k + ρ • EqualityConstrained.constraintGradient c (run.point k)
      (fderiv ℝ c (run.point k) (run.step k)) =
      -gradient f (run.point k) - EqualityConstrained.constraintGradient c (run.point k)
        (run.multiplier k + ρ • c (run.point k)) := by
  -- Fermat stationarity expands directly to the advertised linear system.
  have hstationary := stepModelGradient_eq_zero_of_minimizes f c ρ β
    (run.point k) (run.multiplier k) (run.step k) (run.minimizes_step k)
  simp only [stepModelGradient, map_add, map_smul] at hstationary
  simp only [map_add, map_smul, sub_eq_add_neg]
  rw [← neg_add, eq_neg_iff_add_eq_zero]
  linear_combination (norm := module) hstationary

/-- The constraint linearization error at a completed LALM iteration. -/
@[expose] noncomputable def error
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  c (run.point (k + 1)) - c (run.point k) - fderiv ℝ c (run.point k) (run.step k)

/-- The linearization error is the nonlinear constraint increment minus its derivative
prediction. -/
theorem error_def
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    run.error k =
      c (run.point (k + 1)) - c (run.point k) -
        fderiv ℝ c (run.point k) (run.step k) := rfl

/-- Quadratic model stationarity and the multiplier update imply that the objective
gradient, the constraint adjoint applied to the next multiplier, and the proximal
step term sum to the penalty-scaled constraint adjoint of the nonlinear
linearization error. Both gradients are evaluated at the current primal point. -/
theorem perturbedMultiplierIdentity
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    gradient f (run.point k) + EqualityConstrained.constraintGradient c (run.point k)
      (run.multiplier (k + 1)) + β • run.step k =
      ρ • EqualityConstrained.constraintGradient c (run.point k) (run.error k) := by
  -- Substitute the multiplier update and expose the linearization error once.
  rw [run.multiplier_succ k, run.error_def k]
  simp only [map_add, map_sub, map_smul]
  -- The remaining module identity is exactly the rearranged model optimality equation.
  have hoptimal := run.optimality k
  simp only [map_add, map_smul] at hoptimal
  linear_combination (norm := module) hoptimal

end Run

/-- Half of the constraint-gradient Lipschitz constant used in the quadratic
linearization-error estimate. -/
@[expose] noncomputable def linearizationConstant
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : EqualityConstrained.Regularity f c) : ℝ≥0 :=
  h.constraintGradientLipschitz / 2

/-- The linearization constant is `L_c / 2` for the regularity certificate's
constraint-gradient Lipschitz constant `L_c`. -/
theorem linearizationConstant_def
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : EqualityConstrained.Regularity f c) :
    linearizationConstant h = h.constraintGradientLipschitz / 2 := rfl

/-- The coefficient controlling the contribution of stochastic gradient error
to successive multiplier differences. -/
@[expose]
noncomputable def multiplierErrorConstant
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : EqualityConstrained.Regularity f c) : ℝ :=
  4 / h.licqModulus ^ 2

/-- The multiplier-error constant is four divided by the square of the
regularity certificate's LICQ modulus. -/
theorem multiplierErrorConstant_def
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : EqualityConstrained.Regularity f c) :
    multiplierErrorConstant h = 4 / h.licqModulus ^ 2 := rfl

namespace Run

/-- Segment containment in the regularity region yields the quadratic constraint
linearization-error estimate for one completed iteration. -/
theorem error_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) (k : ℕ)
    (hsegment : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region) :
    ‖run.error k‖ ≤ linearizationConstant h * ‖run.step k‖ ^ 2 := by
  -- Apply the segmentwise Taylor estimate to the constraint map.
  have hremainder := norm_sub_sub_fderiv_le c h.constraintGradientLipschitz h.region
    (run.point k) (run.point (k + 1))
    (fun _ hz ↦ h.differentiableAt_constraint hz) h.lipschitzOn_constraintFDeriv hsegment
  -- The point update identifies the segment displacement with the stored step.
  simpa only [run.error_def, run.point_succ, add_sub_cancel_left,
    linearizationConstant_def, NNReal.coe_div, NNReal.coe_ofNat] using hremainder

/-- A finite prefix is admissible when every completed iteration segment lies in the
regularity region. -/
def IsAdmissiblePrefix
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) (K : ℕ) : Prop :=
  ∀ k < K, segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region

/-- Admissibility of a finite prefix is exactly segment containment for every index
strictly below its number of completed iterations. -/
theorem isAdmissiblePrefix_iff
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ρ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) (K : ℕ) :
    run.IsAdmissiblePrefix h K ↔
      ∀ k < K, segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region := Iff.rfl

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {ρ β : ℝ}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- A run is admissible when every completed-iteration segment lies in the
regularity region. -/
def IsAdmissible (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) : Prop :=
  ∀ k, segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region

/-- Global admissibility is pointwise segment containment at every iteration. -/
theorem isAdmissible_iff (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) :
    run.IsAdmissible h ↔
      ∀ k, segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region := Iff.rfl

/-- Every segment of a globally admissible run lies in the regularity region. -/
theorem IsAdmissible.segment_subset {run : Run f c ρ β x₀ multiplier₀}
    {h : EqualityConstrained.Regularity f c} (h_admissible : run.IsAdmissible h)
    (k : ℕ) : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region :=
  (isAdmissible_iff run h).1 h_admissible k

/-- A globally admissible run has every finite prefix admissible. -/
theorem IsAdmissible.prefix {run : Run f c ρ β x₀ multiplier₀}
    {h : EqualityConstrained.Regularity f c} (h_admissible : run.IsAdmissible h)
    (K : ℕ) : run.IsAdmissiblePrefix h K :=
  (isAdmissiblePrefix_iff run h K).2 (fun k _ ↦ h_admissible.segment_subset k)

/-- Global admissibility is equivalent to admissibility of every finite prefix. -/
theorem isAdmissible_iff_allPrefixes (run : Run f c ρ β x₀ multiplier₀)
    (h : EqualityConstrained.Regularity f c) :
    run.IsAdmissible h ↔ ∀ K, run.IsAdmissiblePrefix h K := by
  constructor
  · intro h_admissible K
    exact h_admissible.prefix K
  · intro h_prefix k
    exact (isAdmissiblePrefix_iff run h (k + 1)).1
      (h_prefix (k + 1)) k (Nat.lt_succ_self k)

end Run

end LALM

end
