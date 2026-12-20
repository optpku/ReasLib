/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.LinearEquality
public import ReasLib.Optimization.LineSearch.Quartering
import ReasLib.Optimization.Constraints.LinearEquality.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quartering line search under linear equality constraints

The line search starts at a feasible point in the affine fiber `Aᵀ x = b`.
At each stage the trial step starts at the larger of twice the preceding
step size and the positive floor `γ`. The search repeatedly quarters that
seed and takes the first step meeting the acceptance test. The run records
the accepted step and quartering count, and the lemmas give positivity of the accepted step and
minimality of the quartering count.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 11.5.
-/

public section

open Matrix

/-- A run of quartering search from a feasible point `x₁` in the matrix equality fiber
`Aᵀ x = b`, with `μ ∈ (0, 1)` and `γ > 0`. The initial step size is `α₀ = 1`. For
each stage `k ≥ 1`, the trial path starts at the current iterate, and the seed
`max (2 * α_(k-1)) γ` is quartered until the stored test at `μ`, the stage, the trial
step and its trial point first holds. The next iterate is the trial point at that step. -/
structure LinearlyConstrainedQuarteringSearchMethod (ambientDim constraintDim : ℕ) where
  constraintMatrix : Matrix (Fin ambientDim) (Fin constraintDim) ℝ
  constraintTarget : EuclideanSpace ℝ (Fin constraintDim)
  μ : ℝ
  γ : ℝ
  initialPoint : EuclideanSpace ℝ (Fin ambientDim)
  trialPoint : ℕ → ℝ → EuclideanSpace ℝ (Fin ambientDim)
  accepts : ℝ → ℕ → ℝ → EuclideanSpace ℝ (Fin ambientDim) → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin ambientDim)
  stepSize : ℕ → ℝ
  quarteringCount : ℕ → ℕ
  mu_mem : μ ∈ Set.Ioo (0 : ℝ) 1
  gamma_pos : 0 < γ
  initialPoint_mem :
    initialPoint ∈ linearlyConstrainedFeasibleSet constraintMatrix constraintTarget
  iterate_one : iterate 1 = initialPoint
  trialPoint_zero :
    ∀ k, 1 ≤ k → trialPoint k 0 = iterate k
  step_zero : stepSize 0 = 1
  step_spec :
    ∀ k, 1 ≤ k →
      IsLinearlyConstrainedQuarteringAcceptedStep
        (fun α ↦ accepts μ k α (trialPoint k α))
        γ
        (stepSize (k - 1))
        (stepSize k)
        (quarteringCount k)
  iterate_succ :
    ∀ k, 1 ≤ k →
      iterate (k + 1) = trialPoint k (stepSize k)

namespace LinearlyConstrainedQuarteringSearchMethod

variable {ambientDim constraintDim : ℕ}

/-- Replace the acceptance test of a quartering run while keeping its other data. At every
stage `k ≥ 1`, the recorded step and quartering count must still satisfy first acceptance
along the trial path for the new test. -/
def withAcceptanceTest
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (test : ℝ → ℕ → ℝ → EuclideanSpace ℝ (Fin ambientDim) → Prop)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      IsLinearlyConstrainedQuarteringAcceptedStep
        (fun α ↦ test method.μ k α (method.trialPoint k α))
        method.γ (method.stepSize (k - 1)) (method.stepSize k) (method.quarteringCount k)) :
    LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim :=
  { method with accepts := test, step_spec := hstep }

/-- The iterate `x_k` of a linearly constrained quartering run at stage `k`. -/
@[expose] def iterateAt
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin ambientDim) :=
  method.iterate k

/-- Explicit stage evaluation gives the stored iterate at that stage. -/
theorem iterateAt_eq
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) (k : ℕ) :
    method.iterateAt k = method.iterate k :=
  rfl

/-- The stage-`k` acceptance test with the stored parameter `μ` fixed, evaluated at
trial step `α` and point `x`. -/
@[expose] def acceptsAt
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin ambientDim)) : Prop :=
  method.accepts method.μ k α x

/-- Acceptance at an explicit trial point is equivalent to the stored test evaluated at
`μ`, the stage `k`, step `α`, and point `x`. -/
theorem acceptsAt_iff
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin ambientDim)) :
    method.acceptsAt k α x ↔ method.accepts method.μ k α x :=
  Iff.rfl

/-- Acceptance at stage `k` and step `α` means the test with parameter `μ` holds on
the trial path at `x_k(α)`. -/
@[expose] def acceptedAt
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) : Prop :=
  method.acceptsAt k α (method.trialPoint k α)

/-- Unfolding `method.acceptedAt k α` shows that it is exactly the trial-path specialization of
`method.acceptsAt k`. -/
theorem acceptedAt_iff_acceptsAt
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) :
    method.acceptedAt k α ↔ method.acceptsAt k α (method.trialPoint k α) :=
  Iff.rfl

/-- Acceptance on the trial path is equivalent to the stored test at the parameter
`μ`, stage `k`, step `α`, and trial point `x_k(α)`. -/
theorem acceptedAt_iff
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) :
    method.acceptedAt k α ↔
      method.accepts method.μ k α (method.trialPoint k α) :=
  by simp [acceptedAt, acceptsAt]

/-- The trial seed at stage `k` is the maximum of twice the previous step and `γ`. -/
@[expose] noncomputable def trialSeedAt
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) : ℝ :=
  linearlyConstrainedQuarteringTrialSeed method.γ (method.stepSize (k - 1))

/-- Unfolding `method.trialSeedAt k` gives `max {2 * α_(k-1), γ}`. -/
theorem trialSeedAt_eq
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) :
    method.trialSeedAt k =
      linearlyConstrainedQuarteringTrialSeed method.γ (method.stepSize (k - 1)) :=
  rfl

/-- The trial step at stage `k` after `j` quarterings of the stage seed. -/
@[expose] noncomputable def trialStepAt
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k j : ℕ) : ℝ :=
  linearlyConstrainedQuarteringTrialStep method.γ (method.stepSize (k - 1)) j

/-- The stage-`k` trial at index `j` uses the scalar quartering schedule with `γ`
and the previous step. -/
theorem trialStepAt_eq
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k j : ℕ) :
    method.trialStepAt k j =
      linearlyConstrainedQuarteringTrialStep method.γ (method.stepSize (k - 1)) j :=
  rfl

/-- The feasible set recorded by `method` is the equality-constrained set `Aᵀ x = b`. -/
@[expose] def feasibleSet
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    Set (EuclideanSpace ℝ (Fin ambientDim)) :=
  linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget

/-- Unfolding `method.feasibleSet` recovers the equality-constrained feasible set of `method`. -/
theorem feasibleSet_eq
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    method.feasibleSet =
      linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget :=
  rfl

/-- Membership in `method.feasibleSet` is exactly the equality constraint system recorded by
`method`. -/
theorem mem_feasibleSet_iff
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (x : EuclideanSpace ℝ (Fin ambientDim)) :
    x ∈ method.feasibleSet ↔
      method.constraintMatrixᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp method.constraintTarget := by
  simpa [feasibleSet] using
    mem_linearlyConstrainedFeasibleSet_iff method.constraintMatrix method.constraintTarget x

/-- The initial point recorded by `method` is feasible for the equality-constrained feasible set
of `method`. -/
theorem initialPoint_mem_feasibleSet
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    method.initialPoint ∈ method.feasibleSet := by
  simpa [feasibleSet] using method.initialPoint_mem

/-- The feasible set recorded by `method` is nonempty. -/
theorem feasibleSet_nonempty
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    method.feasibleSet.Nonempty :=
  ⟨method.initialPoint, method.initialPoint_mem_feasibleSet⟩

/-- The feasible set recorded by `method` is complete. -/
theorem isComplete_feasibleSet
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    IsComplete method.feasibleSet := by
  simpa [LinearlyConstrainedQuarteringSearchMethod.feasibleSet] using
    isComplete_linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget

/-- The feasible set recorded by `method` is convex. -/
theorem convex_feasibleSet
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    Convex ℝ method.feasibleSet := by
  simpa [LinearlyConstrainedQuarteringSearchMethod.feasibleSet] using
    convex_linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget

/-- The first iterate of `method` is the given feasible starting point `x₁`. -/
theorem iterate_one_eq_initialPoint
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) :
    method.iterate 1 = method.initialPoint :=
  method.iterate_one

/-- At every stage `k ≥ 1`, the trial path for stage `k` starts from the current iterate
`x_k(0) = x_k`. -/
theorem trialPoint_zero_eq_iterate
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k) :
    method.trialPoint k 0 = method.iterate k :=
  method.trialPoint_zero k hk

/-- At every stage `k ≥ 1`, the stored step and count satisfy the first-acceptance
condition for the test along the trial path. -/
theorem acceptedStep_spec
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k) :
    IsLinearlyConstrainedQuarteringAcceptedStep
      (method.acceptedAt k)
      method.γ
      (method.stepSize (k - 1))
      (method.stepSize k)
      (method.quarteringCount k) := by
  change IsLinearlyConstrainedQuarteringAcceptedStep
    (fun α ↦ method.acceptedAt k α)
    method.γ
    (method.stepSize (k - 1))
    (method.stepSize k)
    (method.quarteringCount k)
  simpa [acceptedAt, acceptsAt] using method.step_spec k hk

/-- At every stage `k ≥ 1`, the recorded step size is the trial seed divided by `4`
exactly `quarteringCount k` times. -/
theorem stepSize_eq_trialStep
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k) :
    method.stepSize k = method.trialStepAt k (method.quarteringCount k) := by
  simpa [trialStepAt] using (method.acceptedStep_spec hk).1

/-- At every stage `k ≥ 1`, the recorded step satisfies the test along the trial path. -/
theorem stepSize_accepted
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k) :
    method.acceptedAt k (method.stepSize k) :=
  (method.acceptedStep_spec hk).2.1

/-- At every stage `k ≥ 1`, all earlier quartered trial steps are rejected before the recorded
accepted step `α_k`. -/
theorem minimal_quarteringCount
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) {k j : ℕ}
    (hk : 1 ≤ k) (hj : j < method.quarteringCount k) :
    ¬ method.acceptedAt k (method.trialStepAt k j) := by
  simpa [trialStepAt] using (method.acceptedStep_spec hk).2.2 j hj

/-- At every stage `k ≥ 1`, the next iterate is the trial point `x_k(α_k)` at the accepted step. -/
theorem iterate_succ_eq_trialPoint
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k) :
    method.iterate (k + 1) = method.trialPoint k (method.stepSize k) :=
  method.iterate_succ k hk

/-- Every accepted step size of the quartering search is
strictly positive because the trial seed is bounded below by `γ > 0`. -/
lemma stepSize_pos
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < method.stepSize k := by
  -- Rewrite the recorded step as the accepted quartered trial seed.
  rw [LinearlyConstrainedQuarteringSearchMethod.stepSize_eq_trialStep method hk]
  rw [LinearlyConstrainedQuarteringSearchMethod.trialStepAt_eq]
  rw [linearlyConstrainedQuarteringTrialStep_eq]
  -- The seed is at least `γ`, and the quartering denominator is positive.
  refine div_pos ?_ ?_
  · unfold linearlyConstrainedQuarteringTrialSeed
    exact lt_of_lt_of_le method.gamma_pos (le_max_right _ _)
  · exact pow_pos (by norm_num) _

/-- Once an accepted step is smaller than `γ`, it must come
from at least one quartering, so the immediately previous quartered trial step is exactly
`4 * α_k` and is still rejected. -/
lemma previous_quartered_step_rejected
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k)
    (hstep_lt_gamma : method.stepSize k < method.γ) :
    0 < method.quarteringCount k ∧
      let αbar := method.trialStepAt k (method.quarteringCount k - 1)
      αbar = 4 * method.stepSize k ∧ ¬ method.acceptedAt k αbar := by
  have hquarter_pos : 0 < method.quarteringCount k := by
    by_contra hnot_pos
    have hquarter_zero : method.quarteringCount k = 0 := Nat.eq_zero_of_not_pos hnot_pos
    have hstep_eq :
        method.stepSize k = method.trialStepAt k 0 := by
      simpa [hquarter_zero] using
        LinearlyConstrainedQuarteringSearchMethod.stepSize_eq_trialStep method hk
    have hgamma_le_seed : method.γ ≤ method.trialStepAt k 0 := by
      rw [LinearlyConstrainedQuarteringSearchMethod.trialStepAt_eq]
      rw [linearlyConstrainedQuarteringTrialStep_eq]
      simp [linearlyConstrainedQuarteringTrialSeed]
    have hgamma_le_step : method.γ ≤ method.stepSize k := by
      exact hstep_eq ▸ hgamma_le_seed
    exact (not_lt_of_ge hgamma_le_step) hstep_lt_gamma
  have hpred_lt : method.quarteringCount k - 1 < method.quarteringCount k := by
    simpa [Nat.pred_eq_sub_one] using Nat.pred_lt (Nat.ne_of_gt hquarter_pos)
  have hαbar_rejected :
      ¬ method.acceptedAt k (method.trialStepAt k (method.quarteringCount k - 1)) := by
    exact
      LinearlyConstrainedQuarteringSearchMethod.minimal_quarteringCount
        method hk hpred_lt
  have hαbar_eq :
      method.trialStepAt k (method.quarteringCount k - 1) = 4 * method.stepSize k := by
    let q : ℕ := method.quarteringCount k - 1
    have hquarter_eq :
        method.quarteringCount k = q + 1 := by
      calc
        method.quarteringCount k = (method.quarteringCount k - 1).succ := by
          exact (Nat.succ_pred_eq_of_pos hquarter_pos).symm
        _ = q + 1 := by simp [q, Nat.succ_eq_add_one]
    rw [LinearlyConstrainedQuarteringSearchMethod.stepSize_eq_trialStep method hk]
    rw [LinearlyConstrainedQuarteringSearchMethod.trialStepAt_eq]
    rw [LinearlyConstrainedQuarteringSearchMethod.trialStepAt_eq]
    rw [hquarter_eq]
    rw [linearlyConstrainedQuarteringTrialStep_eq]
    rw [linearlyConstrainedQuarteringTrialStep_eq]
    rw [pow_succ]
    have hpow_ne : (4 : ℝ) ^ q ≠ 0 := by positivity
    field_simp [hpow_ne]
    simp
  refine ⟨hquarter_pos, ?_⟩
  -- Package the previous rejected trial step with its exact quartering factor.
  dsimp
  exact ⟨hαbar_eq, hαbar_rejected⟩

end LinearlyConstrainedQuarteringSearchMethod
