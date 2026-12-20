/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.QuarteringSearch
public import ReasLib.Optimization.EqualityConstrained.QuarteringSearch.Problem
import ReasLib.Optimization.EqualityConstrained.LinearStationarity
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import ReasLib.Analysis.Calculus.Gateaux.Segment
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected gradient with quartering line search

Each trial projects an unconstrained gradient step onto the affine feasible
set. Its displacement equals the step size times the negative gradient
projected onto the constraint kernel. Under the sufficient-decrease test,
a lower bound on the objective and uniform continuity of its gradient on the
feasible set yield convergence of the displacement divided by the accepted
step size to zero, in norm. With differentiability at feasible points and
continuity of the gradient there, each accumulation point is feasible and
satisfies the KKT stationarity equation.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 11.5.
-/

public section

noncomputable section

open Filter
open scoped InnerProductSpace

variable {n m : ℕ}

namespace LinearlyConstrainedQuarteringSearchMethod

/-- The projected-gradient trial at stage `k` and step `α` is the nearest feasible point
to `x_k - α • gradient f x_k`. -/
@[expose] noncomputable def projectedTrialPoint
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  nearestPointProjection method.feasibleSet method.feasibleSet_nonempty
    method.isComplete_feasibleSet method.convex_feasibleSet
    (method.iterate k - α • gradient f (method.iterate k))

/-- Evaluating the projected trial gives the nearest-point projection of the gradient step
onto the equality-constrained feasible set. -/
theorem projectedTrialPoint_eq
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (α : ℝ) :
    method.projectedTrialPoint f k α =
      nearestPointProjection method.feasibleSet method.feasibleSet_nonempty
        method.isComplete_feasibleSet method.convex_feasibleSet
        (method.iterate k - α • gradient f (method.iterate k)) :=
  rfl

/-- Every projected-gradient trial point belongs to the run's feasible set. -/
@[simp] theorem projectedTrialPoint_mem_feasibleSet
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (α : ℝ) :
    method.projectedTrialPoint f k α ∈ method.feasibleSet :=
  nearestPointProjection_mem method.feasibleSet method.feasibleSet_nonempty
    method.isComplete_feasibleSet method.convex_feasibleSet
    (method.iterate k - α • gradient f (method.iterate k))

/-- The projected sufficient-decrease test requires the objective drop from the current iterate
to the projected trial to be at least `μ / α` times their squared distance. -/
@[expose] def projectedSufficientDecrease
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (α : ℝ) : Prop :=
  let p := method.projectedTrialPoint f k α
  f p ≤ f (method.iterate k) - method.μ / α * ‖p - method.iterate k‖ ^ (2 : ℕ)

/-- The projected sufficient-decrease test is equivalent to the objective inequality with
the squared projected displacement penalty. -/
theorem projectedSufficientDecrease_iff
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (α : ℝ) :
    method.projectedSufficientDecrease f k α ↔
      let p := method.projectedTrialPoint f k α
      f p ≤ f (method.iterate k) - method.μ / α * ‖p - method.iterate k‖ ^ (2 : ℕ) :=
  Iff.rfl

end LinearlyConstrainedQuarteringSearchMethod

/-- A run follows the projected-gradient trial path for `f` if, at every stage `k ≥ 1`
and trial step `α`, its trial point equals the projection of `x_k - α • gradient f x_k`
onto its feasible set. -/
@[expose] def IsLinearlyConstrainedProjectedTrialPath
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (method : LinearlyConstrainedQuarteringSearchMethod n m) :
    Prop :=
  ∀ k α, 1 ≤ k → method.trialPoint k α = method.projectedTrialPoint f k α

/-- The projected trial path condition is equivalent to the nearest-point projection equation
at all positive stages and all real trial steps. -/
theorem isLinearlyConstrainedProjectedTrialPath_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (method : LinearlyConstrainedQuarteringSearchMethod n m) :
    IsLinearlyConstrainedProjectedTrialPath f method ↔
      ∀ k α, 1 ≤ k →
        method.trialPoint k α =
          nearestPointProjection method.feasibleSet method.feasibleSet_nonempty
            method.isComplete_feasibleSet method.convex_feasibleSet
            (method.iterate k - α • gradient f (method.iterate k)) :=
  Iff.rfl

/-- Every iterate with index at least `1` stays in the
feasible set because each update is a projected trial point. -/
lemma LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method) :
    ∀ {k : ℕ}, 1 ≤ k → method.iterate k ∈ method.feasibleSet := by
  have hsucc : ∀ j : ℕ, method.iterate (j + 1) ∈ method.feasibleSet := by
    intro j
    cases j with
    | zero =>
        -- The first iterate is the given feasible starting point.
        simpa [LinearlyConstrainedQuarteringSearchMethod.iterate_one_eq_initialPoint] using
          method.initialPoint_mem_feasibleSet
    | succ j =>
        have hj : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
        -- Every later iterate is the projected trial point chosen at the previous stage.
        rw [LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint method hj]
        rw [h_projectedTrialPath (j + 1) (method.stepSize (j + 1)) hj]
        exact
          LinearlyConstrainedQuarteringSearchMethod.projectedTrialPoint_mem_feasibleSet
            method f (j + 1) (method.stepSize (j + 1))
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨j, rfl⟩
  simpa [Nat.add_comm] using hsucc j

/-- Successive accepted objective values form an antitone sequence because the
sufficient-decrease test subtracts a nonnegative penalty. -/
private lemma LinearlyConstrainedQuarteringSearchMethod.acceptedObjectiveValues_antitone
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α) :
    Antitone (fun k : ℕ ↦ f (method.iterate (k + 1))) := by
  refine antitone_nat_of_succ_le ?_
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have haccepted :
      method.acceptedAt (k + 1) (method.stepSize (k + 1)) :=
    LinearlyConstrainedQuarteringSearchMethod.stepSize_accepted method hk
  have h_accepts_step :
      (1 ≤ k + 1 → method.acceptedAt (k + 1) (method.stepSize (k + 1))) ↔
        method.projectedSufficientDecrease f (k + 1) (method.stepSize (k + 1)) :=
    h_accepts_eq_11513 (k + 1) (method.stepSize (k + 1))
  have h11513 :
      method.projectedSufficientDecrease f (k + 1) (method.stepSize (k + 1)) :=
    h_accepts_step.1 (fun _ ↦ haccepted)
  have hdecrease :
      f (method.iterate (k + 2)) ≤
        f (method.iterate (k + 1)) -
          method.μ / method.stepSize (k + 1) *
            ‖method.iterate (k + 2) - method.iterate (k + 1)‖ ^ (2 : ℕ) := by
    -- Rewrite the accepted projected trial point as the next iterate.
    simpa [LinearlyConstrainedQuarteringSearchMethod.projectedSufficientDecrease,
      h_projectedTrialPath (k + 1) (method.stepSize (k + 1)) hk,
      LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint method hk,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h11513
  have hμ_nonneg : 0 ≤ method.μ := le_of_lt method.mu_mem.1
  have hstep_nonneg : 0 ≤ method.stepSize (k + 1) := by
    exact le_of_lt (LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk)
  have hnorm_sq_nonneg :
      0 ≤ ‖method.iterate (k + 2) - method.iterate (k + 1)‖ ^ (2 : ℕ) := by
    positivity
  have hpenalty_nonneg :
      0 ≤ method.μ / method.stepSize (k + 1) *
        ‖method.iterate (k + 2) - method.iterate (k + 1)‖ ^ (2 : ℕ) := by
    exact mul_nonneg (div_nonneg hμ_nonneg hstep_nonneg) hnorm_sq_nonneg
  -- Dropping the nonnegative penalty term yields monotonic decrease.
  exact le_trans hdecrease (sub_le_self _ hpenalty_nonneg)

/-- The accepted-step sufficient decrease makes the objective
drops `f(x_(k+1)) - f(x_(k+2))` tend to zero because the feasible objective values form a
bounded antitone real sequence. -/
private lemma objective_drop_tendsto_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_bddBelow : BddBelow (f '' method.feasibleSet))
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α) :
    Tendsto (fun k : ℕ ↦ f (method.iterate (k + 1)) - f (method.iterate (k + 2)))
      atTop (nhds 0) := by
  have h_iterate_mem :
      ∀ {k : ℕ}, 1 ≤ k → method.iterate k ∈ method.feasibleSet :=
    LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet f method h_projectedTrialPath
  have h_antitone :=
    LinearlyConstrainedQuarteringSearchMethod.acceptedObjectiveValues_antitone
      f method h_projectedTrialPath h_accepts_eq_11513
  have h_range_bddBelow :
      BddBelow (Set.range (fun k : ℕ ↦ f (method.iterate (k + 1)))) := by
    rcases h_bddBelow with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hc ⟨method.iterate (k + 1), h_iterate_mem (Nat.succ_le_succ (Nat.zero_le k)), rfl⟩
  let l : ℝ := ⨅ k : ℕ, f (method.iterate (k + 1))
  have hl :
      Tendsto (fun k : ℕ ↦ f (method.iterate (k + 1))) atTop (nhds l) := by
    simpa [l] using tendsto_atTop_ciInf h_antitone h_range_bddBelow
  have hl_succ :
      Tendsto (fun k : ℕ ↦ f (method.iterate (k + 2))) atTop (nhds l) := by
    simpa [Nat.add_assoc] using (Filter.tendsto_add_atTop_iff_nat 1).2 hl
  -- Subtract the shifted convergent objective sequence from the original one.
  simpa [Nat.add_assoc] using hl.sub hl_succ

/-- Each projected trial displacement is the orthogonal
projection of the ambient gradient step onto the kernel of the linear constraints. -/
lemma LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_eq_starProjection
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    method.trialPoint k α - method.iterate k =
      (LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)).starProjection
        (-α • gradient f (method.iterate k)) := by
  let problem := method.toLinearEqualityConstrainedProblem f
  have hx : method.iterate k ∈ problem :=
    (method.mem_toLinearEqualityConstrainedProblem_iff f _).2
      (method.iterate_mem_feasibleSet f h_projectedTrialPath hk)
  rw [h_projectedTrialPath k α hk, LinearlyConstrainedQuarteringSearchMethod.projectedTrialPoint_eq]
  simpa only [problem, LinearlyConstrainedQuarteringSearchMethod.toLinearEqualityConstrainedProblem,
    LinearEqualityConstrainedProblem.feasibleSet,
    LinearlyConstrainedQuarteringSearchMethod.feasibleSet, sub_eq_add_neg, neg_smul] using
    problem.projection_sub_eq_kernel_starProjection hx (-α • gradient f (method.iterate k))

/-- Projected trial displacements scale homogeneously with the
trial step because they are orthogonal projections onto the kernel directions. -/
lemma LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_homogeneous
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    β • (method.trialPoint k α - method.iterate k) =
      α • (method.trialPoint k β - method.iterate k) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)
  -- Rewrite both displacements as kernel projections of scalar multiples of the gradient step.
  rw [LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_eq_starProjection f method h_projectedTrialPath hk α]
  rw [LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_eq_starProjection f method h_projectedTrialPath hk β]
  simp [smul_smul, mul_comm]

namespace LinearlyConstrainedQuarteringSearchMethod

/-- At a positive stage, dividing the projected trial displacement norm by any positive
trial step gives the same ratio as at the accepted step. -/
lemma trialRatio_eq_stepRatio
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    ‖method.trialPoint k α - method.iterate k‖ / α =
      ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k := by
  have hstep_pos : 0 < method.stepSize k :=
    LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk
  have hscaled :
      method.stepSize k • (method.trialPoint k α - method.iterate k) =
        α • (method.iterate (k + 1) - method.iterate k) := by
    -- Use homogeneity, then rewrite the accepted trial point as the next iterate.
    simpa [LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint method hk] using
      LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_homogeneous
        f method h_projectedTrialPath hk α (method.stepSize k)
  have hnorm_scaled :
      method.stepSize k * ‖method.trialPoint k α - method.iterate k‖ =
        α * ‖method.iterate (k + 1) - method.iterate k‖ := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hstep_pos, abs_of_pos hα] using
      congrArg norm hscaled
  -- Dividing the norm identity by the positive step sizes gives the normalized ratio identity.
  field_simp [ne_of_gt hα, ne_of_gt hstep_pos] at hnorm_scaled ⊢
  linarith

/-- At a positive stage, the accepted displacement norm divided by the accepted step size
equals the norm of the ambient gradient projected onto the transpose constraint kernel. -/
lemma stepRatio_eq_constraintKernelProjectionNorm
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k =
      ‖(LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)).starProjection
          (gradient f (method.iterate k))‖ := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)
  have hstep_pos : 0 < method.stepSize k :=
    LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk
  have hdisp :
      method.iterate (k + 1) - method.iterate k =
        K.starProjection (-method.stepSize k • gradient f (method.iterate k)) := by
    -- Rewrite the accepted displacement through the same star-projection normal form as every
    -- positive projected trial step.
    simpa [K, LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint method hk] using
      LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_eq_starProjection
        f method h_projectedTrialPath hk (method.stepSize k)
  -- The star-projection is linear, so the normalized accepted displacement is exactly the norm of
  -- the projected feasible-direction gradient component.
  rw [hdisp]
  simp [K, norm_smul, Real.norm_eq_abs, abs_of_pos hstep_pos, ne_of_gt hstep_pos]

end LinearlyConstrainedQuarteringSearchMethod

/-- The last rejected quartered step has the same normalized
projected displacement as the accepted step, and its displacement norm is exactly four times the
accepted one. -/
lemma LinearlyConstrainedQuarteringSearchMethod.rejected_trial_ratio_eq
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k)
    (hquarter : 0 < method.quarteringCount k) :
    let αbar := method.trialStepAt k (method.quarteringCount k - 1)
    ‖method.trialPoint k αbar - method.iterate k‖ / αbar =
        ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k ∧
      ‖method.trialPoint k αbar - method.iterate k‖ =
        (αbar / method.stepSize k) * ‖method.iterate (k + 1) - method.iterate k‖ := by
  dsimp
  let αbar := method.trialStepAt k (method.quarteringCount k - 1)
  have hαbar_eq : αbar = 4 * method.stepSize k := by
    -- Consecutive quartered trial steps differ by the factor `4`.
    have hαbar_eq_raw :
        method.trialStepAt k (method.quarteringCount k - 1) = 4 * method.stepSize k := by
      let q : ℕ := method.quarteringCount k - 1
      have hquarter_eq :
          method.quarteringCount k = q + 1 := by
        calc
          method.quarteringCount k = (method.quarteringCount k - 1).succ := by
            exact (Nat.succ_pred_eq_of_pos hquarter).symm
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
      simp [q]
    simpa [αbar] using hαbar_eq_raw
  have hstep_pos : 0 < method.stepSize k := LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk
  have hαbar_pos : 0 < αbar := by
    rw [hαbar_eq]
    positivity
  have hratio_eq := trialRatio_eq_stepRatio f method h_projectedTrialPath hk hαbar_pos
  refine ⟨hratio_eq, ?_⟩
  calc
    ‖method.trialPoint k αbar - method.iterate k‖ =
        (‖method.trialPoint k αbar - method.iterate k‖ / αbar) * αbar := by
          field_simp [ne_of_gt hαbar_pos]
    _ = (αbar / method.stepSize k) * ‖method.iterate (k + 1) - method.iterate k‖ := by
          rw [hratio_eq]
          simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- For a positive trial step, the negative gradient pairing with the projected
displacement is at least its squared norm divided by the trial step. -/
private lemma projected_trial_projection_inner_lower_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    ‖method.trialPoint k α - method.iterate k‖ ^ (2 : ℕ) / α ≤
      -inner ℝ (method.trialPoint k α - method.iterate k) (gradient f (method.iterate k)) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)
  let δ := method.trialPoint k α - method.iterate k
  let v := -α • gradient f (method.iterate k)
  have hδ : δ = K.starProjection v := by
    -- Rewrite the projected displacement by the star-projection identity just established.
    simpa [K, δ, v] using
      LinearlyConstrainedQuarteringSearchMethod.projected_trial_displacement_eq_starProjection f method h_projectedTrialPath hk α
  have hδ_mem : δ ∈ K := by
    rw [hδ]
    exact Submodule.starProjection_apply_mem K v
  have hδ_self : K.starProjection δ = δ := by
    exact (Submodule.starProjection_eq_self_iff (K := K)).2 hδ_mem
  have hproj_proj : K.starProjection (K.starProjection v) = K.starProjection v := by
    exact
      (Submodule.starProjection_eq_self_iff (K := K)).2
        (Submodule.starProjection_apply_mem K v)
  have hinner_eq : inner ℝ δ δ = inner ℝ δ v := by
    -- Self-adjointness of the orthogonal projection turns the projected vector against `v`
    -- into its inner product with itself.
    simpa [hδ, hproj_proj, real_inner_comm] using
      (Submodule.inner_starProjection_left_eq_right (K := K) v (K.starProjection v))
  have hnumerator :
      ‖δ‖ ^ (2 : ℕ) = -α * inner ℝ δ (gradient f (method.iterate k)) := by
    -- The projection identity converts the norm square into the source pairing with `-α ∇f(x_k)`.
    calc
      ‖δ‖ ^ (2 : ℕ) = inner ℝ δ δ := by
        exact (real_inner_self_eq_norm_sq δ).symm
      _ = inner ℝ δ v := hinner_eq
      _ = -α * inner ℝ δ (gradient f (method.iterate k)) := by
        simpa [v] using
          (real_inner_smul_right δ (gradient f (method.iterate k)) (-α))
  have hquotient :
      ‖δ‖ ^ (2 : ℕ) / α = -inner ℝ δ (gradient f (method.iterate k)) := by
    -- Dividing the exact numerator identity by the positive step size gives the source equality.
    rw [hnumerator]
    field_simp [ne_of_gt hα]
  exact le_of_eq (by simpa [δ] using hquotient)

/-- A positive projected trial satisfies sufficient decrease if its first-order upper model
has remainder at most `ε ‖Δ‖`, its normalized displacement is at least `δ`, and
`ε ≤ (1 - μ) * δ`. -/
lemma LinearlyConstrainedQuarteringSearchMethod.projectedSufficientDecrease_of_upper_model
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) {α ε δ : ℝ} (hα : 0 < α)
    (hmodel :
      f (method.trialPoint k α) ≤
        f (method.iterate k) +
          inner ℝ (method.trialPoint k α - method.iterate k) (gradient f (method.iterate k)) +
            ε * ‖method.trialPoint k α - method.iterate k‖)
    (hratio :
      δ ≤ ‖method.trialPoint k α - method.iterate k‖ / α)
    (hε : ε ≤ (1 - method.μ) * δ) :
    method.projectedSufficientDecrease f k α := by
  let Δ := method.trialPoint k α - method.iterate k
  have hΔ_nonneg : 0 ≤ ‖Δ‖ := norm_nonneg _
  have h_one_sub_mu_nonneg : 0 ≤ 1 - method.μ := by
    exact sub_nonneg.mpr (le_of_lt method.mu_mem.2)
  have hproj :
      ‖Δ‖ ^ (2 : ℕ) / α ≤ -inner ℝ Δ (gradient f (method.iterate k)) := by
    -- The projected-trial variational inequality gives the source lower bound on
    -- `-⟪Δ, ∇ f(x_k)⟫`.
    simpa [Δ] using
      projected_trial_projection_inner_lower_bound
        f method h_projectedTrialPath hk hα
  have hratio_mul :
      δ * ‖Δ‖ ≤ ‖Δ‖ ^ (2 : ℕ) / α := by
    -- Multiply the normalized-ratio lower bound by the displacement norm.
    have hratio' : α * δ ≤ ‖Δ‖ := by
      simpa [Δ, mul_comm] using (le_div_iff₀ hα).mp hratio
    have hscaled :
        α * δ * ‖Δ‖ ≤ ‖Δ‖ ^ (2 : ℕ) := by
      simpa [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_right hratio' hΔ_nonneg
    exact
      (le_div_iff₀ hα).2 <|
        by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hεterm :
      ε * ‖Δ‖ ≤ ((1 - method.μ) / α) * ‖Δ‖ ^ (2 : ℕ) := by
    -- The same ratio lower bound upgrades the `ε ‖Δ‖` remainder into the missing
    -- `(1 - μ) / α * ‖Δ‖²` Armijo slack.
    have hεterm₁ :
        ε * ‖Δ‖ ≤ ((1 - method.μ) * δ) * ‖Δ‖ := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hε hΔ_nonneg
    have hεterm₂ :
        ((1 - method.μ) * δ) * ‖Δ‖ ≤
          (1 - method.μ) * (‖Δ‖ ^ (2 : ℕ) / α) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hratio_mul h_one_sub_mu_nonneg
    exact le_trans hεterm₁ <|
      by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hεterm₂
  have hmodel' :
      f (method.trialPoint k α) ≤
        f (method.iterate k) - method.μ / α * ‖Δ‖ ^ (2 : ℕ) := by
    -- Combine the linear upper model with the projection lower bound and the slack estimate.
    have hinner :
        inner ℝ Δ (gradient f (method.iterate k)) ≤ -(‖Δ‖ ^ (2 : ℕ) / α) := by
      simpa only [neg_neg] using (neg_le_neg hproj)
    have hsum :
        inner ℝ Δ (gradient f (method.iterate k)) + ε * ‖Δ‖ ≤
          -(method.μ / α) * ‖Δ‖ ^ (2 : ℕ) := by
      calc
        inner ℝ Δ (gradient f (method.iterate k)) + ε * ‖Δ‖
            ≤ -(‖Δ‖ ^ (2 : ℕ) / α) + (((1 - method.μ) / α) * ‖Δ‖ ^ (2 : ℕ)) := by
                exact add_le_add hinner hεterm
        _ = -(method.μ / α) * ‖Δ‖ ^ (2 : ℕ) := by
              ring
    have hmodel'' :
        f (method.trialPoint k α) ≤
          f (method.iterate k) +
            (inner ℝ Δ (gradient f (method.iterate k)) + ε * ‖Δ‖) := by
      simpa [Δ, add_assoc] using hmodel
    have htail :
        f (method.iterate k) +
            (inner ℝ Δ (gradient f (method.iterate k)) + ε * ‖Δ‖) ≤
          f (method.iterate k) - method.μ / α * ‖Δ‖ ^ (2 : ℕ) := by
      have htail' :
          f (method.iterate k) +
              (inner ℝ Δ (gradient f (method.iterate k)) + ε * ‖Δ‖) ≤
            f (method.iterate k) + (-(method.μ / α) * ‖Δ‖ ^ (2 : ℕ)) := by
        simpa [add_assoc, add_left_comm, add_comm] using
          add_le_add_left hsum (f (method.iterate k))
      calc
        f (method.iterate k) +
            (inner ℝ Δ (gradient f (method.iterate k)) + ε * ‖Δ‖)
            ≤ f (method.iterate k) + (-(method.μ / α) * ‖Δ‖ ^ (2 : ℕ)) := htail'
        _ = f (method.iterate k) - method.μ / α * ‖Δ‖ ^ (2 : ℕ) := by
              ring
    exact le_trans hmodel'' htail
  -- Rewrite the source projected point back to `method.trialPoint k α`.
  rw [LinearlyConstrainedQuarteringSearchMethod.projectedSufficientDecrease]
  simpa [Δ, h_projectedTrialPath k α hk]
    using hmodel'

/-- If the accepted displacement ratios do not tend to `0`,
one can extract a strictly monotone stage subsequence with a fixed positive lower ratio bound. -/
private lemma bad_ratio_subsequence
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_not_tendsto :
      ¬ Tendsto
        (fun k : ℕ ↦
          ‖method.iterate (k + 2) - method.iterate (k + 1)‖ / method.stepSize (k + 1))
        atTop
        (nhds 0)) :
    ∃ δ > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j : ℕ,
        δ ≤
          ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖ /
            method.stepSize (φ j + 1) := by
  let ratio : ℕ → ℝ :=
    fun k : ℕ ↦
      ‖method.iterate (k + 2) - method.iterate (k + 1)‖ / method.stepSize (k + 1)
  rw [Metric.tendsto_atTop] at h_not_tendsto
  push Not at h_not_tendsto
  rcases h_not_tendsto with ⟨δ, hδ, hbad⟩
  have h_freq : ∃ᶠ n in atTop, δ ≤ dist (ratio n) 0 :=
    (Filter.frequently_atTop).2 hbad
  obtain ⟨φ, hφmono, hφbad⟩ := Filter.extraction_of_frequently_atTop h_freq
  refine ⟨δ, hδ, φ, hφmono, ?_⟩
  intro j
  have hratio_nonneg : 0 ≤ ratio (φ j) := by
    refine div_nonneg (norm_nonneg _) ?_
    exact le_of_lt <|
      LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method (Nat.succ_le_succ (Nat.zero_le (φ j)))
  have hstep_abs :
      |method.stepSize (φ j + 1)| = method.stepSize (φ j + 1) := by
    exact abs_of_pos <|
      LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method (Nat.succ_le_succ (Nat.zero_le (φ j)))
  -- The extracted frequent tail gives the fixed positive lower bound on the normalized step.
  simpa [ratio, dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hratio_nonneg, hstep_abs] using
    hφbad j

/-- A subsequence with a uniform positive lower bound on the normalized displacement
forces both the accepted displacements and the accepted step sizes to vanish along that
subsequence. -/
private lemma bad_ratio_subsequence_forces_small_steps
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α)
    {δ : ℝ} (hδ : 0 < δ)
    {φ : ℕ → ℕ}
    (h_drop_subseq :
      Tendsto (fun j : ℕ ↦ f (method.iterate (φ j + 1)) - f (method.iterate (φ j + 2)))
        atTop (nhds 0))
    (h_lower :
      ∀ j : ℕ,
        δ ≤
          ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖ /
            method.stepSize (φ j + 1)) :
    Tendsto
        (fun j : ℕ ↦ ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖)
        atTop
        (nhds 0) ∧
      Tendsto
        (fun j : ℕ ↦ method.stepSize (φ j + 1))
        atTop
        (nhds 0) := by
  let drop : ℕ → ℝ :=
    fun k : ℕ ↦ f (method.iterate (k + 1)) - f (method.iterate (k + 2))
  let disp : ℕ → ℝ :=
    fun k : ℕ ↦ ‖method.iterate (k + 2) - method.iterate (k + 1)‖
  have h_drop : Tendsto (fun j : ℕ ↦ drop (φ j)) atTop (nhds 0) := h_drop_subseq
  have h_drop_lower :
      ∀ j : ℕ, method.μ * δ * disp (φ j) ≤ drop (φ j) := by
    intro j
    let k : ℕ := φ j + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (φ j))
    have h_accepts_step :
        (1 ≤ k → method.acceptedAt k (method.stepSize k)) ↔
          method.projectedSufficientDecrease f k (method.stepSize k) :=
      h_accepts_eq_11513 k (method.stepSize k)
    have h11513 :
        method.projectedSufficientDecrease f k (method.stepSize k) :=
      h_accepts_step.1
        (fun _ ↦ LinearlyConstrainedQuarteringSearchMethod.stepSize_accepted method hk)
    have hdecrease :
        f (method.iterate (k + 1)) +
            method.μ / method.stepSize k *
              ‖method.iterate (k + 1) - method.iterate k‖ ^ (2 : ℕ) ≤
          f (method.iterate k) := by
      have hproj_eq :
          method.iterate (k + 1) =
            nearestPointProjection
              method.feasibleSet
              method.feasibleSet_nonempty
              (LinearlyConstrainedQuarteringSearchMethod.isComplete_feasibleSet method)
              (LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method)
              (method.iterate k - method.stepSize k • gradient f (method.iterate k)) := by
        rw [LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint method hk]
        simpa [LinearlyConstrainedQuarteringSearchMethod.projectedTrialPoint_eq, sub_eq_add_neg] using
          h_projectedTrialPath k (method.stepSize k) hk
      have hdecrease' :
          f (method.iterate (k + 1)) ≤
            f (method.iterate k) -
              method.μ / method.stepSize k *
                ‖method.iterate (k + 1) - method.iterate k‖ ^ (2 : ℕ) := by
        have h11513' := h11513
        rw [LinearlyConstrainedQuarteringSearchMethod.projectedSufficientDecrease,
          LinearlyConstrainedQuarteringSearchMethod.projectedTrialPoint_eq] at h11513'
        rw [show
              nearestPointProjection
                  method.feasibleSet
                  method.feasibleSet_nonempty
                  (LinearlyConstrainedQuarteringSearchMethod.isComplete_feasibleSet method)
                  (LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method)
                  (method.iterate k - method.stepSize k • gradient f (method.iterate k)) =
                method.iterate (k + 1) from hproj_eq.symm] at h11513'
        -- First rewrite the accepted projected point into the next iterate.
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h11513'
      -- Rewrite the accepted projected trial point as the next iterate at stage `k`.
      linarith
    have h_ratio_scaled :
        method.μ * δ * ‖method.iterate (k + 1) - method.iterate k‖ ≤
          method.μ / method.stepSize k *
            ‖method.iterate (k + 1) - method.iterate k‖ ^ (2 : ℕ) := by
      have hscale_nonneg :
          0 ≤ method.μ * ‖method.iterate (k + 1) - method.iterate k‖ := by
        exact mul_nonneg (le_of_lt method.mu_mem.1) (norm_nonneg _)
      have hscaled := mul_le_mul_of_nonneg_left (h_lower j) hscale_nonneg
      simpa [k, disp, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, mul_assoc] using hscaled
    have h_penalty_le :
        method.μ / method.stepSize k *
            ‖method.iterate (k + 1) - method.iterate k‖ ^ (2 : ℕ) ≤
          f (method.iterate k) - f (method.iterate (k + 1)) := by
      linarith
    have h_bound_k :
        method.μ * δ * ‖method.iterate (k + 1) - method.iterate k‖ ≤
          f (method.iterate k) - f (method.iterate (k + 1)) :=
      le_trans h_ratio_scaled h_penalty_le
    simpa [k, drop, disp, Nat.add_assoc] using h_bound_k
  have h_disp_zero :
      Tendsto (fun j : ℕ ↦ disp (φ j)) atTop (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    have hcoef_pos : 0 < method.μ * δ := mul_pos method.mu_mem.1 hδ
    have hbound_pos : 0 < method.μ * δ * ε := mul_pos hcoef_pos hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_drop (method.μ * δ * ε) hbound_pos
    refine ⟨N, ?_⟩
    intro j hj
    have hdrop_nonneg : 0 ≤ drop (φ j) := by
      exact le_trans (by positivity) (h_drop_lower j)
    have hdrop_small : drop (φ j) < method.μ * δ * ε := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hdrop_nonneg] using hN j hj
    have hdisp_small :
        method.μ * δ * disp (φ j) < method.μ * δ * ε :=
      lt_of_le_of_lt (h_drop_lower j) hdrop_small
    have hdisp_lt : disp (φ j) < ε :=
      lt_of_mul_lt_mul_left hdisp_small hcoef_pos.le
    simpa [disp, dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hdisp_lt
  have h_step_zero :
      Tendsto (fun j : ℕ ↦ method.stepSize (φ j + 1)) atTop (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    have hbound_pos : 0 < δ * ε := mul_pos hδ hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_disp_zero (δ * ε) hbound_pos
    refine ⟨N, ?_⟩
    intro j hj
    have hstep_pos :
        0 < method.stepSize (φ j + 1) := by
      exact LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method (Nat.succ_le_succ (Nat.zero_le (φ j)))
    have hdisp_small :
        disp (φ j) < δ * ε := by
      simpa [disp, dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN j hj
    have hstep_scaled :
        δ * method.stepSize (φ j + 1) ≤ disp (φ j) := by
      exact (le_div_iff₀ hstep_pos).mp (h_lower j)
    have hstep_small_scaled :
        δ * method.stepSize (φ j + 1) < δ * ε :=
      lt_of_le_of_lt hstep_scaled hdisp_small
    have hstep_small :
        method.stepSize (φ j + 1) < ε :=
      lt_of_mul_lt_mul_left hstep_small_scaled hδ.le
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hstep_pos.le] using hstep_small
  exact ⟨h_disp_zero, h_step_zero⟩

/-- Uniform continuity of the ambient gradient on the feasible
set gives the corresponding operator-norm deviation bound for the dual gradient field along every
short feasible segment. -/
private lemma feasible_gradient_functional_deviation_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_uniformContinuousOn : UniformContinuousOn (gradient f) method.feasibleSet) :
    ∀ ε > 0, ∃ η > 0, ∀ {x y : EuclideanSpace ℝ (Fin n)},
      x ∈ method.feasibleSet →
      y ∈ method.feasibleSet →
      ‖y - x‖ < η →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • (y - x))) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)‖ ≤ ε := by
  rw [Metric.uniformContinuousOn_iff] at h_uniformContinuousOn
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := h_uniformContinuousOn ε hε
  refine ⟨η, hη_pos, ?_⟩
  intro x y hx hy hxy t ht
  have hzt_mem : x + t • (y - x) ∈ method.feasibleSet := by
    -- Convexity keeps the whole feasible segment inside the affine constraint set.
    exact
      (LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method).add_smul_sub_mem
        hx hy ht
  have hzt_dist :
      dist (x + t • (y - x)) x < η := by
    have ht_abs : |t| ≤ 1 := by
      simpa [abs_of_nonneg ht.1] using ht.2
    have hnorm_le :
        ‖t • (y - x)‖ ≤ ‖y - x‖ := by
      calc
        ‖t • (y - x)‖ = |t| * ‖y - x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖y - x‖ := by
              exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)
        _ = ‖y - x‖ := by ring
    have hdist_le :
        dist (x + t • (y - x)) x ≤ ‖y - x‖ := by
      simpa [dist_eq_norm] using hnorm_le
    exact lt_of_le_of_lt hdist_le hxy
  have hgrad_dist :
      dist (gradient f (x + t • (y - x))) (gradient f x) < ε :=
    hη (x + t • (y - x)) hzt_mem x hx hzt_dist
  have hgrad_norm :
      ‖gradient f (x + t • (y - x)) - gradient f x‖ < ε := by
    simpa [dist_eq_norm] using hgrad_dist
  -- `toDual` preserves norms, so the same bound holds for the derivative field used later.
  have hdual_dist :
      ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient f (x + t • (y - x)) - gradient f x)‖ < ε := by
    rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map]
    exact hgrad_norm
  have htoDual_sub :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient f (x + t • (y - x)) - gradient f x) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • (y - x))) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) := by
    exact
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_sub
        (gradient f (x + t • (y - x)))
        (gradient f x)
  exact le_of_lt <| by
    rw [← htoDual_sub]
    exact hdual_dist

/-- Ambient differentiability on the feasible set and uniform continuity of the gradient
give a uniform first-order remainder bound along sufficiently short feasible segments. -/
private lemma feasible_segment_first_order_remainder_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_diffOn : ∀ z ∈ method.feasibleSet, DifferentiableAt ℝ f z)
    (h_uniformContinuousOn : UniformContinuousOn (gradient f) method.feasibleSet) :
    ∀ ε > 0, ∃ η > 0, ∀ {x y : EuclideanSpace ℝ (Fin n)},
      x ∈ method.feasibleSet →
      y ∈ method.feasibleSet →
      ‖y - x‖ < η →
      ‖f y - f x - inner ℝ (y - x) (gradient f x)‖ ≤ ε * ‖y - x‖ := by
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ :=
    feasible_gradient_functional_deviation_bound f method h_uniformContinuousOn ε hε
  refine ⟨η, hη_pos, ?_⟩
  intro x y hx hy hxy
  have hGateaux :
      ∀ z ∈ method.feasibleSet,
        IsGateauxDerivativeWithinAt ℝ method.feasibleSet f z
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z)) := by
    intro z hz
    -- The derivative field for the segment remainder theorem is the ambient gradient field.
    exact (h_diffOn z hz).hasGradientAt.hasFDerivAt.isGateauxDerivativeWithinAt
      method.feasibleSet
  have hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • (y - x))) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)‖ ≤ ε := by
    intro t ht
    -- The previously proved uniform-continuity estimate already controls the whole segment.
    exact hη hx hy hxy t ht
  have hremainder :
      ‖f y - f x -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)) (y - x)‖ ≤
        ε * ‖y - x‖ := by
    -- Apply the segment remainder bound on the convex feasible affine set.
    exact
      norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
        (D := method.feasibleSet)
        (F := f)
        (F' := fun z => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z))
        (x := x)
        (y := y)
        (z := x)
        (C := ε)
        (LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method)
        hGateaux
        hbound
        hy
        hx
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hremainder

/-- The uniform feasible-segment remainder bound yields the
one-sided first-order upper model used in the rejected-step contradiction. -/
private lemma uniform_feasible_segment_first_order_upper_model
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_diffOn : ∀ z ∈ method.feasibleSet, DifferentiableAt ℝ f z)
    (h_uniformContinuousOn : UniformContinuousOn (gradient f) method.feasibleSet) :
    ∀ ε > 0, ∃ η > 0, ∀ {x y : EuclideanSpace ℝ (Fin n)},
      x ∈ method.feasibleSet →
      y ∈ method.feasibleSet →
      ‖y - x‖ < η →
      f y ≤ f x + inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖ := by
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ :=
    feasible_segment_first_order_remainder_bound
      f method h_diffOn h_uniformContinuousOn ε hε
  refine ⟨η, hη_pos, ?_⟩
  intro x y hx hy hxy
  have hremainder :
      ‖f y - f x - inner ℝ (y - x) (gradient f x)‖ ≤ ε * ‖y - x‖ :=
    hη hx hy hxy
  have hscalar_bound :
      f y - f x - inner ℝ (y - x) (gradient f x) ≤ ε * ‖y - x‖ := by
    -- The scalar remainder is bounded above by its absolute value.
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hremainder)
  have hsub_le :
      f y - f x ≤ inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖ := by
    linarith
  have hfinal :
      f y ≤ f x + (inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖) := by
    linarith
  simpa [add_assoc, add_left_comm, add_comm] using hfinal

/-- At an ambient differentiability point, the first-order
Taylor remainder is uniformly dominated by `ε ‖y - x‖` on a small neighborhood of `x`. -/
private lemma feasible_segment_first_order_upper_model
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)}
    (h_diffAt : DifferentiableAt ℝ f x) :
    ∀ ε > 0, ∃ η > 0, ∀ {y : EuclideanSpace ℝ (Fin n)},
      ‖y - x‖ < η →
      f y ≤ f x + inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖ := by
  intro ε hε
  have h_tendsto :
      Tendsto
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖)
        (nhds x)
        (nhds 0) := by
    -- The differentiability of `f` at `x` gives the little-o Taylor remainder ratio.
    simpa [real_inner_comm] using
      (hasGradientAt_iff_tendsto (f := f) (f' := gradient f x) (x := x)).1 h_diffAt.hasGradientAt
  rw [Metric.tendsto_nhds] at h_tendsto
  have hnear := h_tendsto ε hε
  rcases Metric.mem_nhds_iff.1 hnear with ⟨η, hη_pos, hη⟩
  refine ⟨η, hη_pos, ?_⟩
  intro y hy
  have hy_ball : y ∈ Metric.ball x η := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hratio_lt :
      ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ < ε := by
    have := hη hy_ball
    have hratio_nonneg :
        0 ≤ ‖y - x‖⁻¹ * ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ := by
      positivity
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hratio_nonneg] using this
  have hnorm_bound :
      ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ ≤ ε * ‖y - x‖ := by
    by_cases hdist : ‖y - x‖ = 0
    · have hyx : y = x := by
        exact sub_eq_zero.mp (norm_eq_zero.mp hdist)
      subst hyx
      simp
    · have hdist_pos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist)
      have hdiv_lt :
          ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ / ‖y - x‖ < ε := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hratio_lt
      have hbound_lt :
          ‖f y - f x - inner ℝ (gradient f x) (y - x)‖ <
            ε * ‖y - x‖ := by
        exact (div_lt_iff₀ hdist_pos).1 hdiv_lt
      exact le_of_lt hbound_lt
  have hscalar_bound :
      f y - f x - inner ℝ (gradient f x) (y - x) ≤ ε * ‖y - x‖ := by
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hnorm_bound)
  have hsub_le :
      f y - f x ≤ ε * ‖y - x‖ + inner ℝ (gradient f x) (y - x) := by
    exact (sub_le_iff_le_add).1 hscalar_bound
  have hfinal :
      f y ≤ f x + (ε * ‖y - x‖ + inner ℝ (gradient f x) (y - x)) := by
    linarith
  simpa [real_inner_comm, add_assoc, add_left_comm, add_comm] using hfinal

/-- A projected trial step whose normalized displacement is at
least `δ` forces the ambient gradient norm at the base iterate to be at least `δ`. -/
private lemma projected_trial_gradient_norm_lower_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {k : ℕ} (hk : 1 ≤ k) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hratio : δ ≤ ‖method.trialPoint k α - method.iterate k‖ / α) :
    δ ≤ ‖gradient f (method.iterate k)‖ := by
  let Δ := method.trialPoint k α - method.iterate k
  have hΔ_nonneg : 0 ≤ ‖Δ‖ := norm_nonneg _
  have hΔ_pos : 0 < ‖Δ‖ := by
    have hscaled : α * δ ≤ ‖Δ‖ := by
      simpa [Δ, mul_comm] using (le_div_iff₀ hα).mp hratio
    exact lt_of_lt_of_le (mul_pos hα hδ) hscaled
  have hproj :
      ‖Δ‖ ^ (2 : ℕ) / α ≤ -inner ℝ Δ (gradient f (method.iterate k)) := by
    -- The source projection inequality controls the directional pairing from below.
    simpa [Δ] using
      projected_trial_projection_inner_lower_bound
        f method h_projectedTrialPath hk hα
  have hinner_le :
      -inner ℝ Δ (gradient f (method.iterate k)) ≤
        ‖Δ‖ * ‖gradient f (method.iterate k)‖ := by
    -- Cauchy-Schwarz turns the pairing into a gradient-norm upper bound.
    exact le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
  have hquotient :
      ‖Δ‖ / α ≤ ‖gradient f (method.iterate k)‖ := by
    have hupper :
        ‖Δ‖ ^ (2 : ℕ) / α ≤ ‖Δ‖ * ‖gradient f (method.iterate k)‖ :=
      le_trans hproj hinner_le
    have hupper' :
        (‖Δ‖ / α) * ‖Δ‖ ≤ ‖gradient f (method.iterate k)‖ * ‖Δ‖ := by
      simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hupper
    exact le_of_mul_le_mul_right (by simpa [mul_comm] using hupper') hΔ_pos
  exact le_trans hratio hquotient

/-- Once the ambient gradient is uniformly continuous on the
feasible set and its norm at the base point is bounded below by `δ`, the first-order upper bound holds
uniformly on all sufficiently short feasible displacements with coefficient `(1 - μ) δ`. -/
private lemma uniform_feasible_upper_model_of_gradient_norm_lower_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_uniformContinuousOn : UniformContinuousOn (gradient f) method.feasibleSet)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ {x y : EuclideanSpace ℝ (Fin n)},
      x ∈ method.feasibleSet →
      y ∈ method.feasibleSet →
      δ ≤ ‖gradient f x‖ →
      ‖y - x‖ < η →
      f y ≤
        f x + inner ℝ (y - x) (gradient f x) + ((1 - method.μ) * δ) * ‖y - x‖ := by
  let ε : ℝ := min ((1 - method.μ) * δ) (δ / 2)
  have hε_pos : 0 < ε := by
    -- Choose a uniform modulus that simultaneously controls the model remainder and keeps the
    -- nearby feasible gradients away from zero.
    refine lt_min ?_ ?_
    · exact mul_pos (sub_pos.mpr method.mu_mem.2) hδ
    · positivity
  have hε_le_model : ε ≤ (1 - method.μ) * δ := min_le_left _ _
  have hε_le_half : ε ≤ δ / 2 := min_le_right _ _
  obtain ⟨η, hη_pos, hη⟩ :=
    feasible_gradient_functional_deviation_bound f method h_uniformContinuousOn ε hε_pos
  refine ⟨η, hη_pos, ?_⟩
  intro x y hx hy hgrad_lower hxy
  let D : Set (EuclideanSpace ℝ (Fin n)) := method.feasibleSet ∩ Metric.ball x η
  have hxD : x ∈ D := by
    refine ⟨hx, ?_⟩
    simpa [D, Metric.mem_ball] using hη_pos
  have hyD : y ∈ D := by
    refine ⟨hy, ?_⟩
    simpa [D, Metric.mem_ball, dist_eq_norm] using hxy
  have hGateaux :
      ∀ z ∈ D,
        IsGateauxDerivativeWithinAt ℝ D f z
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z)) := by
    intro z hz
    have hz_feasible : z ∈ method.feasibleSet := hz.1
    have hzx : ‖z - x‖ < η := by
      simpa [D, Metric.mem_ball, dist_eq_norm] using hz.2
    have hdual_dev :
        ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)‖ ≤ ε := by
      simpa using hη hx hz_feasible hzx 1 (by simp)
    have htoDual_sub :
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z - gradient f x) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) := by
      exact
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_sub (gradient f z) (gradient f x)
    have hgrad_dev :
        ‖gradient f z - gradient f x‖ ≤ ε := by
      have hgrad_dev' :
          ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z - gradient f x)‖ ≤ ε := by
        rw [htoDual_sub]
        exact hdual_dev
      rwa [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map] at hgrad_dev'
    have hgrad_dev_rev :
        ‖gradient f x - gradient f z‖ ≤ ε := by
      simpa [norm_sub_rev] using hgrad_dev
    have hnorm_lower :
        δ / 2 ≤ ‖gradient f z‖ := by
      have htriangle :
          ‖gradient f x‖ ≤ ‖gradient f x - gradient f z‖ + ‖gradient f z‖ := by
        simpa [sub_eq_add_neg, add_assoc] using
          (norm_add_le (gradient f x - gradient f z) (gradient f z))
      linarith
    have hgrad_nonzero : gradient f z ≠ 0 := by
      intro hz_zero
      have : (δ / 2 : ℝ) ≤ 0 := by simpa [hz_zero] using hnorm_lower
      linarith
    have hdiffAt : DifferentiableAt ℝ f z := by
      by_contra h_not_diff
      exact hgrad_nonzero <| by
        simpa using
          (gradient_eq_zero_of_not_differentiableAt (𝕜 := ℝ) (f := f) (x := z) h_not_diff)
    -- Nonvanishing of `gradient f` on the short feasible neighborhood upgrades the within-set
    -- derivative data to the ambient-gradient Gateaux formula needed by the segment theorem.
    exact hdiffAt.hasGradientAt.hasFDerivAt.isGateauxDerivativeWithinAt D
  have hremainder :
      ‖f y - f x - inner ℝ (y - x) (gradient f x)‖ ≤ ε * ‖y - x‖ := by
    have hbound :
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • (y - x))) -
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)‖ ≤ ε := by
      intro t ht
      exact hη hx hy hxy t ht
    have hremainder' :
        ‖f y - f x -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)) (y - x)‖ ≤
          ε * ‖y - x‖ := by
      -- Restrict the segment theorem to the short feasible neighborhood where the ambient
      -- gradient is known to be the true derivative field.
      exact
        norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
          (D := D)
          (F := f)
          (F' := fun z => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z))
          (x := x)
          (y := y)
          (z := x)
          (C := ε)
          ((LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method).inter
            (convex_ball x η))
          hGateaux
          hbound
          hyD
          hxD
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hremainder'
  have hscalar_bound :
      f y - f x - inner ℝ (y - x) (gradient f x) ≤ ε * ‖y - x‖ := by
    -- Pass from the norm control on the remainder to the one-sided model inequality.
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hremainder)
  have hmodel_bound :
      ε * ‖y - x‖ ≤ ((1 - method.μ) * δ) * ‖y - x‖ := by
    exact mul_le_mul_of_nonneg_right hε_le_model (norm_nonneg _)
  have hsub_le :
      f y - f x ≤ inner ℝ (y - x) (gradient f x) + ((1 - method.μ) * δ) * ‖y - x‖ := by
    linarith
  have hfinal :
      f y ≤
        f x + (inner ℝ (y - x) (gradient f x) + ((1 - method.μ) * δ) * ‖y - x‖) := by
    linarith
  simpa [add_assoc, add_left_comm, add_comm] using hfinal

/-- In a projected quartering run with the sufficient-decrease test, the norm of the accepted
displacement divided by the accepted step size tends to zero. The objective is continuously
differentiable and bounded below on the feasible set, and its ambient gradient is uniformly
continuous there. -/
theorem LinearlyConstrainedQuarteringSearchMethod.tendsto_norm_iterate_sub_div_stepSize
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_contDiffOn : ContDiffOn ℝ 1 f method.feasibleSet)
    (h_bddBelow : BddBelow (f '' method.feasibleSet))
    (h_uniformContinuousOn : UniformContinuousOn (gradient f) method.feasibleSet)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α) :
    Tendsto
      (fun k : ℕ ↦ ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k)
      atTop
      (nhds 0) := by
  have h_accepts_pos :
      ∀ k α, 1 ≤ k → (method.acceptedAt k α ↔ method.projectedSufficientDecrease f k α) := by
    intro k α hk
    constructor
    · intro haccepted
      exact (h_accepts_eq_11513 k α).1 (fun _ ↦ haccepted)
    · intro hdecrease
      exact (h_accepts_eq_11513 k α).2 hdecrease hk
  have _ : ContDiffOn ℝ 1 f method.feasibleSet := h_contDiffOn
  by_contra h_not_tendsto
  let ratio : ℕ → ℝ :=
    fun k : ℕ ↦ ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k
  have h_iterate_mem :
      ∀ {k : ℕ}, 1 ≤ k → method.iterate k ∈ method.feasibleSet :=
    LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet f method h_projectedTrialPath
  have h_drop_zero :=
    objective_drop_tendsto_zero f method h_bddBelow h_projectedTrialPath h_accepts_eq_11513
  have h_not_tendsto_shift :
      ¬ Tendsto
        (fun k : ℕ ↦
          ‖method.iterate (k + 2) - method.iterate (k + 1)‖ / method.stepSize (k + 1))
        atTop
        (nhds 0) := by
    intro h_shift
    have h_ratio_tail :
        Tendsto (fun k : ℕ ↦ ratio (k + 1)) atTop (nhds 0) := by
      simpa [ratio, Nat.add_assoc] using h_shift
    exact h_not_tendsto ((Filter.tendsto_add_atTop_iff_nat 1).1 h_ratio_tail)
  obtain ⟨δ, hδ, φ, hφmono, hφbad⟩ :=
    bad_ratio_subsequence method h_not_tendsto_shift
  have h_small_steps :=
    bad_ratio_subsequence_forces_small_steps
      f method h_projectedTrialPath h_accepts_eq_11513 hδ
      (h_drop_zero.comp hφmono.tendsto_atTop) hφbad
  have h_disp_subseq_zero :
      Tendsto
        (fun j : ℕ ↦ ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖)
        atTop
        (nhds 0) :=
    h_small_steps.1
  have h_step_subseq_zero :
      Tendsto
        (fun j : ℕ ↦ method.stepSize (φ j + 1))
        atTop
        (nhds 0) :=
    h_small_steps.2
  have h_step_lt_gamma_eventually :
      ∀ᶠ j in atTop, method.stepSize (φ j + 1) < method.γ := by
    -- The accepted step sizes on the bad subsequence tend to `0`, so they are eventually
    -- smaller than the Step-2 lower seed `γ`.
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.1 h_step_subseq_zero method.γ method.gamma_pos
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro j hj
    have hstep_pos :
        0 < method.stepSize (φ j + 1) := by
      exact LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method (Nat.succ_le_succ (Nat.zero_le (φ j)))
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hstep_pos.le] using hN j hj
  have h_rejected_transfer_eventually :
      ∀ᶠ j in atTop,
        let k := φ j + 1
        let αbar := method.trialStepAt k (method.quarteringCount k - 1)
        δ ≤ ‖method.trialPoint k αbar - method.iterate k‖ / αbar ∧
          αbar = 4 * method.stepSize k ∧
          ¬ method.acceptedAt k αbar ∧
          ‖method.trialPoint k αbar - method.iterate k‖ =
            4 * ‖method.iterate (k + 1) - method.iterate k‖ := by
    filter_upwards [h_step_lt_gamma_eventually] with j hj
    let k : ℕ := φ j + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (φ j))
    rcases LinearlyConstrainedQuarteringSearchMethod.previous_quartered_step_rejected (method := method) hk hj with
      ⟨hquarter, hαbar_eq, hαbar_rejected⟩
    let αbar : ℝ := method.trialStepAt k (method.quarteringCount k - 1)
    have hratio_pair :
        ‖method.trialPoint k αbar - method.iterate k‖ / αbar =
            ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k ∧
          ‖method.trialPoint k αbar - method.iterate k‖ =
            (αbar / method.stepSize k) * ‖method.iterate (k + 1) - method.iterate k‖ := by
      simpa [αbar] using
        LinearlyConstrainedQuarteringSearchMethod.rejected_trial_ratio_eq f method h_projectedTrialPath hk hquarter
    have hδ_transfer :
        δ ≤ ‖method.trialPoint k αbar - method.iterate k‖ / αbar := by
      calc
        δ ≤
            ‖method.iterate (k + 1) - method.iterate k‖ /
              method.stepSize k := by
              simpa [k] using hφbad j
        _ = ‖method.trialPoint k αbar - method.iterate k‖ / αbar := by
              simpa using hratio_pair.1.symm
    have hnorm_eq :
        ‖method.trialPoint k αbar - method.iterate k‖ =
          4 * ‖method.iterate (k + 1) - method.iterate k‖ := by
      have hstep_ne : method.stepSize k ≠ 0 := ne_of_gt (LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk)
      have hαbar_eq' : αbar = 4 * method.stepSize k := by
        simpa [αbar] using hαbar_eq
      calc
        ‖method.trialPoint k αbar - method.iterate k‖ =
            (αbar / method.stepSize k) *
              ‖method.iterate (k + 1) - method.iterate k‖ := hratio_pair.2
        _ = ((4 * method.stepSize k) / method.stepSize k) *
              ‖method.iterate (k + 1) - method.iterate k‖ := by
              rw [hαbar_eq']
        _ = 4 * ‖method.iterate (k + 1) - method.iterate k‖ := by
              field_simp [hstep_ne]
    dsimp [k, αbar]
    exact ⟨hδ_transfer, hαbar_eq, hαbar_rejected, hnorm_eq⟩
  -- The rejected displacements are four times the accepted displacements, so they also tend
  -- to zero. Their normalized lower bound keeps the gradient nonzero on a short feasible
  -- neighborhood, where ambient differentiability gives a first-order upper model.
  obtain ⟨η, hη_pos, hη_model⟩ :=
    uniform_feasible_upper_model_of_gradient_norm_lower_bound
      f method h_uniformContinuousOn hδ
  have h_small_disp_eventually :
      ∀ᶠ j in atTop,
        ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖ < η / 4 := by
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.1 h_disp_subseq_zero (η / 4) (by positivity)
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro j hj
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN j hj
  have h_rejected_accepted_eventually :
      ∀ᶠ j in atTop,
        let k := φ j + 1
        let αbar := method.trialStepAt k (method.quarteringCount k - 1)
        method.acceptedAt k αbar := by
    filter_upwards
      [h_rejected_transfer_eventually, h_small_disp_eventually]
      with j hj_rejected hj_small
    let k : ℕ := φ j + 1
    let αbar : ℝ := method.trialStepAt k (method.quarteringCount k - 1)
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (φ j))
    rcases hj_rejected with ⟨hδ_ratio, hαbar_eq, hαbar_rejected, hnorm_eq⟩
    have hx : method.iterate k ∈ method.feasibleSet := h_iterate_mem hk
    have hy : method.trialPoint k αbar ∈ method.feasibleSet := by
      rw [h_projectedTrialPath k αbar hk]
      exact
        LinearlyConstrainedQuarteringSearchMethod.projectedTrialPoint_mem_feasibleSet
          method f k αbar
    have hαbar_eq' : αbar = 4 * method.stepSize k := by
      simpa [k, αbar] using hαbar_eq
    have hαbar_pos : 0 < αbar := by
      have hstep_pos : 0 < method.stepSize k := LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk
      rw [hαbar_eq']
      nlinarith
    have hgrad_lower :
        δ ≤ ‖gradient f (method.iterate k)‖ := by
      -- The rejected-step ratio lower bound already forces a nontrivial ambient gradient.
      exact
        projected_trial_gradient_norm_lower_bound
          f method h_projectedTrialPath hk hαbar_pos hδ hδ_ratio
    have hdisp_lt : ‖method.trialPoint k αbar - method.iterate k‖ < η := by
      rw [hnorm_eq]
      nlinarith
    have hmodel :
        f (method.trialPoint k αbar) ≤
          f (method.iterate k) +
            inner ℝ (method.trialPoint k αbar - method.iterate k)
              (gradient f (method.iterate k)) +
              ((1 - method.μ) * δ) * ‖method.trialPoint k αbar - method.iterate k‖ := by
      -- Apply the uniform short-step upper model at the rejected quartered step.
      exact hη_model hx hy hgrad_lower hdisp_lt
    have hacceptance :
        method.projectedSufficientDecrease f k αbar := by
      -- The source Armijo acceptance test follows from the upper model and ratio bound.
      exact
        LinearlyConstrainedQuarteringSearchMethod.projectedSufficientDecrease_of_upper_model
          f method h_projectedTrialPath hk hαbar_pos hmodel hδ_ratio le_rfl
    exact (h_accepts_pos k αbar hk).2 hacceptance
  have h_eventually_false : ∀ᶠ j : ℕ in atTop, False := by
    filter_upwards
      [h_rejected_transfer_eventually, h_rejected_accepted_eventually]
      with j hj_rejected hj_accepted
    exact hj_rejected.2.2.1 hj_accepted
  rcases Filter.eventually_atTop.1 h_eventually_false with ⟨N, hN⟩
  exact hN N le_rfl

namespace LinearlyConstrainedQuarteringSearchMethod

/-- A limit of sampled feasible iterates is feasible by closedness of the affine constraint set. -/
private lemma accumulationPoint_mem_feasibleSet
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.feasibleSet := by
  -- Every sampled iterate is feasible, so closedness passes feasibility to the limit point.
  exact
    IsClosed.mem_of_tendsto
      ((LinearlyConstrainedQuarteringSearchMethod.isComplete_feasibleSet method).isClosed)
      hxStar <|
      Eventually.of_forall fun k ↦
        LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet
          f method h_projectedTrialPath
          (Nat.succ_le_succ (Nat.zero_le (φ k)))

/-- When a strictly increasing subsequence of iterates converges, its objective limit and
monotonicity imply that successive objective drops tend to zero. -/
private lemma subsequenceObjectiveDrop_tendsto_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_diffAt_feasible : ∀ x ∈ method.feasibleSet, DifferentiableAt ℝ f x)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    Tendsto (fun k : ℕ ↦ f (method.iterate (k + 1)) - f (method.iterate (k + 2)))
      atTop (nhds 0) := by
  have hxStarFeasible :
      xStar ∈ method.feasibleSet :=
    accumulationPoint_mem_feasibleSet f method h_projectedTrialPath hxStar
  have h_antitone :
      Antitone (fun k : ℕ ↦ f (method.iterate (k + 1))) :=
    acceptedObjectiveValues_antitone f method h_projectedTrialPath h_accepts_eq_11513
  have h_obj_subseq :
      Tendsto (fun k : ℕ ↦ f (method.iterate (φ k + 1))) atTop (nhds (f xStar)) := by
    have h_contWithin : ContinuousWithinAt f method.feasibleSet xStar :=
      (h_diffAt_feasible xStar hxStarFeasible).continuousAt.continuousWithinAt
    -- Restrict the convergent subsequence to the feasible set, then apply continuity on that set.
    exact h_contWithin.tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun k : ℕ ↦ method.iterate (φ k + 1)) hxStar <|
        Eventually.of_forall fun k ↦
          LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet
            f method h_projectedTrialPath
            (Nat.succ_le_succ (Nat.zero_le (φ k)))
  have h_obj :
      Tendsto (fun k : ℕ ↦ f (method.iterate (k + 1))) atTop (nhds (f xStar)) := by
    -- An antitone real sequence converges to the same limit as any convergent subsequence.
    exact
      (tendsto_iff_tendsto_subseq_of_antitone h_antitone hφ.tendsto_atTop).2
        h_obj_subseq
  have h_obj_succ :
      Tendsto (fun k : ℕ ↦ f (method.iterate (k + 2))) atTop (nhds (f xStar)) := by
    simpa [Nat.add_assoc] using (Filter.tendsto_add_atTop_iff_nat 1).2 h_obj
  -- Subtract the shifted convergent objective sequence from the original one.
  simpa [Nat.add_assoc] using h_obj.sub h_obj_succ

/-- If one positive projected-gradient step fixes a feasible point, the variational
pairing criterion gives fixedness for all steps between zero and that step. -/
private lemma projectionFixedInterval_of_fixedPositiveStep
    (problem : LinearEqualityConstrainedProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : xStar ∈ problem)
    {α0 : ℝ}
    (hα0 : 0 < α0)
    (hfixed :
      nearestPointProjection
          problem.feasibleSet
          ⟨xStar, hxStar⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (xStar - α0 • gradient problem.objective xStar) = xStar) :
    ∃ δBar : ℝ,
      0 < δBar ∧
        ∀ α ∈ Set.Icc (0 : ℝ) δBar,
          nearestPointProjection
              problem.feasibleSet
              ⟨xStar, hxStar⟩
              problem.isComplete_feasibleSet
              problem.convex_feasibleSet
              (xStar - α • gradient problem.objective xStar) = xStar := by
  have hpair :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ problem → 0 ≤ inner ℝ (x - xStar) (gradient problem.objective xStar) :=
    (LinearEqualityConstrainedProblem.projection_fixed_iff_nonnegative_pairing
      problem xStar hxStar
      (gradient problem.objective xStar) hα0).1 hfixed
  refine ⟨α0, hα0, ?_⟩
  intro α hα
  rcases hα with ⟨hα_nonneg, _hα_le⟩
  rcases eq_or_lt_of_le hα_nonneg with rfl | hα_pos
  · -- The zero step is fixed because `xStar` is already feasible.
    simpa using
      nearestPointProjection_eq_self
        problem.feasibleSet
        ⟨xStar, hxStar⟩
        problem.isComplete_feasibleSet
        problem.convex_feasibleSet
        hxStar
  · -- The pairing condition obtained from the positive fixed point handles every smaller step.
    exact
      (LinearEqualityConstrainedProblem.projection_fixed_iff_nonnegative_pairing
        problem xStar hxStar
        (gradient problem.objective xStar) hα_pos).2 hpair

/-- If the projected unit step moves a feasible point, the constraint-kernel component
of the gradient direction has strictly positive norm. -/
private lemma constraintKernelProjectionNorm_pos_of_nonfixedProjection
    (problem : LinearEqualityConstrainedProblem n m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ problem) (g : EuclideanSpace ℝ (Fin n))
    (hprojection :
      nearestPointProjection
          problem.feasibleSet
          ⟨x, hx⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (x - g) ≠ x) :
    0 <
      ‖(LinearMap.ker (Matrix.toEuclideanLin problem.constraintMatrix.transpose)).starProjection
          g‖ := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin problem.constraintMatrix.transpose)
  by_contra hnonpos
  have hnorm_zero :
      ‖K.starProjection g‖ = 0 := by
    exact le_antisymm (le_of_not_gt hnonpos) (norm_nonneg _)
  have hstar_zero : K.starProjection g = 0 := norm_eq_zero.mp hnorm_zero
  have hdisp_zero :
      nearestPointProjection
          problem.feasibleSet
          ⟨x, hx⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (x - g) - x = 0 := by
    -- Rewrite the projection displacement into the kernel projection normal form.
    calc
      nearestPointProjection
          problem.feasibleSet
          ⟨x, hx⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (x - g) - x
          =
            K.starProjection (-g) := by
              simpa [K, sub_eq_add_neg] using
                problem.projection_sub_eq_kernel_starProjection hx (-g)
      _ = -K.starProjection g := by simp
      _ = 0 := by simp [hstar_zero]
  -- Vanishing of the kernel component forces the projection to fix `x`.
  exact hprojection (sub_eq_zero.mp hdisp_zero)

/-- In the absence of a positive interval of fixed projected-gradient steps, the projected
unit step moves the feasible point. -/
private lemma unitProjectionNonfixed_of_noProjectionFixedInterval
    (problem : LinearEqualityConstrainedProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : xStar ∈ problem)
    (hNoInterval :
      ¬ ∃ δBar : ℝ,
        0 < δBar ∧
          ∀ α ∈ Set.Icc (0 : ℝ) δBar,
            nearestPointProjection
                problem.feasibleSet
                ⟨xStar, hxStar⟩
                problem.isComplete_feasibleSet
                problem.convex_feasibleSet
                (xStar - α • gradient problem.objective xStar) = xStar) :
    nearestPointProjection
        problem.feasibleSet
        ⟨xStar, hxStar⟩
        problem.isComplete_feasibleSet
        problem.convex_feasibleSet
        (xStar - gradient problem.objective xStar) ≠ xStar := by
  intro hfixed
  -- A fixed unit step would extend to a full positive interval by the affine projection lemma.
  exact hNoInterval <|
    projectionFixedInterval_of_fixedPositiveStep
      problem xStar hxStar zero_lt_one <| by
        simpa using hfixed

/-- Continuity of the ambient gradient on the feasible set gives convergence of its
constraint-kernel projection norm along a converging subsequence of iterates. -/
private lemma constraintKernelProjectionNorm_tendsto_alongAccumulation
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_gradientContinuousOn : ContinuousOn (gradient f) method.feasibleSet)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦
        ‖(LinearMap.ker
            (Matrix.toEuclideanLin method.constraintMatrix.transpose)).starProjection
            (gradient f (method.iterate (φ k + 1)))‖)
      atTop
      (nhds
        ‖(LinearMap.ker
            (Matrix.toEuclideanLin method.constraintMatrix.transpose)).starProjection
            (gradient f xStar)‖) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)
  have hxStarFeasible :
      xStar ∈ method.feasibleSet :=
    accumulationPoint_mem_feasibleSet f method h_projectedTrialPath hxStar
  have hgrad_cont :
      ContinuousWithinAt (gradient f) method.feasibleSet xStar :=
    h_gradientContinuousOn xStar hxStarFeasible
  have hproj_cont :
      ContinuousWithinAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖K.starProjection (gradient f x)‖)
        method.feasibleSet
        xStar := by
    have houter :
        ContinuousWithinAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖K.starProjection y‖)
          Set.univ
          (gradient f xStar) :=
      (K.starProjection.continuous.norm).continuousWithinAt
    exact houter.comp hgrad_cont (by intro y hy; simp)
  -- Restrict the convergent subsequence to the feasible set, then apply the projected-gradient
  -- continuity there.
  exact hproj_cont.tendsto.comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun k : ℕ ↦ method.iterate (φ k + 1)) hxStar <|
      Eventually.of_forall fun k ↦
        LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet
          f method h_projectedTrialPath
          (Nat.succ_le_succ (Nat.zero_le (φ k)))

/-- If the normalized accepted displacements stay uniformly positive along a converging
subsequence of iterates, the accepted displacements and step sizes both tend to zero there. -/
private lemma accumulationRatioLowerBoundForcesSmallSteps
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_diffAt_feasible : ∀ x ∈ method.feasibleSet, DifferentiableAt ℝ f x)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    {δ : ℝ} (hδ : 0 < δ)
    (h_lower :
      ∀ j : ℕ,
        δ ≤
          ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖ /
            method.stepSize (φ j + 1)) :
    Tendsto
        (fun j : ℕ ↦ ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖)
        atTop
        (nhds 0) ∧
      Tendsto
        (fun j : ℕ ↦ method.stepSize (φ j + 1))
        atTop
        (nhds 0) := by
  have h_drop_zero :=
    subsequenceObjectiveDrop_tendsto_zero
      f method h_diffAt_feasible h_projectedTrialPath h_accepts_eq_11513 hφ hxStar
  exact bad_ratio_subsequence_forces_small_steps
    f method h_projectedTrialPath h_accepts_eq_11513 hδ
    (h_drop_zero.comp hφ.tendsto_atTop) h_lower

/-- Continuity of the ambient gradient on the feasible set gives a uniform first-order
upper bound on short feasible segments starting near `xStar`. -/
private lemma localUniformFeasibleUpperModelNearAccumulation
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_diffAt_feasible : ∀ x ∈ method.feasibleSet, DifferentiableAt ℝ f x)
    (h_gradientContinuousOn : ContinuousOn (gradient f) method.feasibleSet)
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ η > 0, ∀ {x y : EuclideanSpace ℝ (Fin n)},
      x ∈ method.feasibleSet →
      y ∈ method.feasibleSet →
      ‖x - xStar‖ < ρ →
      ‖y - x‖ < η →
      f y ≤ f x + inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖ := by
  let D0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xStar 1 ∩ method.feasibleSet
  have hD0compact : IsCompact D0 := by
    simpa [D0, Set.inter_comm] using
      (isCompact_closedBall xStar (1 : ℝ)).inter_right
        ((LinearlyConstrainedQuarteringSearchMethod.isComplete_feasibleSet method).isClosed)
  have hUniform : UniformContinuousOn (gradient f) D0 := by
    -- Compactness converts the local continuity hypothesis on the feasible set into a usable
    -- uniform modulus on a fixed closed feasible neighborhood of `xStar`.
    refine hD0compact.uniformContinuousOn_of_continuous ?_
    exact h_gradientContinuousOn.mono (by intro z hz; exact hz.2)
  rw [Metric.uniformContinuousOn_iff] at hUniform
  obtain ⟨η0, hη0_pos, hη0⟩ := hUniform ε hε
  let ρ : ℝ := min (1 / 4 : ℝ) (η0 / 2)
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρ_le_quarter : ρ ≤ 1 / 4 := by
    exact min_le_left _ _
  have hρ_le_eta0 : ρ ≤ η0 := by
    have hhalf_le : η0 / 2 ≤ η0 := by linarith
    exact le_trans (min_le_right _ _) hhalf_le
  refine ⟨ρ, hρ_pos, ρ, hρ_pos, ?_⟩
  intro x y hx hy hx_near hxy
  let D : Set (EuclideanSpace ℝ (Fin n)) := method.feasibleSet ∩ Metric.ball x ρ
  have hxD : x ∈ D := by
    refine ⟨hx, ?_⟩
    simpa [D, Metric.mem_ball] using hρ_pos
  have hyD : y ∈ D := by
    refine ⟨hy, ?_⟩
    simpa [D, Metric.mem_ball, dist_eq_norm] using hxy
  have hxD0 : x ∈ D0 := by
    refine ⟨?_, hx⟩
    have hx_lt_one : dist x xStar < 1 := by
      have hρ_lt_one : ρ < 1 := by
        nlinarith [hρ_le_quarter]
      simpa [dist_eq_norm] using lt_of_lt_of_le hx_near (le_of_lt hρ_lt_one)
    exact le_of_lt hx_lt_one
  have hGateaux :
      ∀ z ∈ D,
        IsGateauxDerivativeWithinAt ℝ D f z
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z)) := by
    intro z hz
    exact (h_diffAt_feasible z hz.1).hasGradientAt.hasFDerivAt.isGateauxDerivativeWithinAt D
  have hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • (y - x))) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)‖ ≤ ε := by
    intro t ht
    have hzt_feasible : x + t • (y - x) ∈ method.feasibleSet := by
      exact
        (LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method).add_smul_sub_mem
          hx hy ht
    have ht_abs : |t| ≤ 1 := by
      simpa [abs_of_nonneg ht.1] using ht.2
    have hnorm_le :
        ‖t • (y - x)‖ ≤ ‖y - x‖ := by
      calc
        ‖t • (y - x)‖ = |t| * ‖y - x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖y - x‖ := by
              exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)
        _ = ‖y - x‖ := by ring
    have hdist_le :
        dist (x + t • (y - x)) x ≤ ‖y - x‖ := by
      simpa [dist_eq_norm] using hnorm_le
    have hzt_dist_x : dist (x + t • (y - x)) x < η0 := by
      exact lt_of_le_of_lt hdist_le (lt_of_lt_of_le hxy hρ_le_eta0)
    have hztD0 : x + t • (y - x) ∈ D0 := by
      refine ⟨?_, hzt_feasible⟩
      have hx_dist : dist x xStar < ρ := by
        simpa [dist_eq_norm] using hx_near
      have hzt_dist : dist (x + t • (y - x)) x < ρ := by
        exact lt_of_le_of_lt hdist_le hxy
      have hzt_lt_one : dist (x + t • (y - x)) xStar < 1 := by
        have hsum_lt :
            dist (x + t • (y - x)) x + dist x xStar < ρ + ρ :=
          add_lt_add hzt_dist hx_dist
        have htriangle :
            dist (x + t • (y - x)) xStar ≤
              dist (x + t • (y - x)) x + dist x xStar :=
          dist_triangle _ _ _
        nlinarith
      exact le_of_lt hzt_lt_one
    have hgrad_dist :
        dist (gradient f (x + t • (y - x))) (gradient f x) < ε :=
      hη0 (x + t • (y - x)) hztD0 x hxD0 hzt_dist_x
    have hgrad_norm :
        ‖gradient f (x + t • (y - x)) - gradient f x‖ < ε := by
      simpa [dist_eq_norm] using hgrad_dist
    have hdual_dist :
        ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient f (x + t • (y - x)) - gradient f x)‖ < ε := by
      rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map]
      exact hgrad_norm
    have htoDual_sub :
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient f (x + t • (y - x)) - gradient f x) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • (y - x))) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) := by
      exact
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_sub
          (gradient f (x + t • (y - x)))
          (gradient f x)
    exact le_of_lt <| by
      rw [← htoDual_sub]
      exact hdual_dist
  have hremainder :
      ‖f y - f x - inner ℝ (y - x) (gradient f x)‖ ≤ ε * ‖y - x‖ := by
    have hremainder' :
        ‖f y - f x -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)) (y - x)‖ ≤
          ε * ‖y - x‖ := by
      -- Apply the segment remainder estimate on the short feasible neighborhood where the
      -- derivative field is the ambient gradient and the gradient deviation is uniformly bounded.
      exact
        norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
          (D := D)
          (F := f)
          (F' := fun z => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z))
          (x := x)
          (y := y)
          (z := x)
          (C := ε)
          ((LinearlyConstrainedQuarteringSearchMethod.convex_feasibleSet method).inter
            (convex_ball x ρ))
          hGateaux
          hbound
          hyD
          hxD
    simpa [D, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hremainder'
  have hscalar_bound :
      f y - f x - inner ℝ (y - x) (gradient f x) ≤ ε * ‖y - x‖ := by
    -- Pass from the norm remainder bound to the one-sided upper estimate for sufficient decrease.
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hremainder)
  have hsub_le :
      f y - f x ≤ inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖ := by
    linarith
  have hfinal :
      f y ≤ f x + (inner ℝ (y - x) (gradient f x) + ε * ‖y - x‖) := by
    linarith
  simpa [add_assoc, add_left_comm, add_comm] using hfinal

/-- In a projected quartering run using the sufficient-decrease test, a limit of a strictly
increasing subsequence of positive-stage iterates is feasible and satisfies `∇f(xStar) = Aλ`
for some multiplier `λ`. The objective is differentiable at every feasible point and its ambient
gradient is continuous on the feasible set. -/
theorem accumulationPoint_kktSystem
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (method : LinearlyConstrainedQuarteringSearchMethod n m)
    (h_diffAt_feasible : ∀ x ∈ method.feasibleSet, DifferentiableAt ℝ f x)
    (h_gradientContinuousOn : ContinuousOn (gradient f) method.feasibleSet)
    (h_projectedTrialPath : IsLinearlyConstrainedProjectedTrialPath f method)
    (h_accepts_eq_11513 :
      ∀ k α, (1 ≤ k → method.acceptedAt k α) ↔
        method.projectedSufficientDecrease f k α)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    ∃ multiplier : EuclideanSpace ℝ (Fin m),
      xStar ∈ method.toLinearEqualityConstrainedProblem f ∧
        gradient f xStar = method.constraintMatrix.mulVec multiplier := by
  let problem := method.toLinearEqualityConstrainedProblem f
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin method.constraintMatrix.transpose)
  have hxStarFeasible :
      xStar ∈ method.feasibleSet :=
    accumulationPoint_mem_feasibleSet f method h_projectedTrialPath hxStar
  have hxStarProblem : xStar ∈ problem :=
    (method.mem_toLinearEqualityConstrainedProblem_iff f xStar).2 hxStarFeasible
  have hDiffAt : DifferentiableAt ℝ f xStar :=
    h_diffAt_feasible xStar hxStarFeasible
  suffices hfixed :
      ∃ δBar : ℝ,
        0 < δBar ∧
          ∀ α ∈ Set.Icc (0 : ℝ) δBar,
            nearestPointProjection
                problem.feasibleSet
                ⟨xStar, hxStarProblem⟩
                problem.isComplete_feasibleSet
                problem.convex_feasibleSet
                (xStar - α • gradient problem.objective xStar) = xStar by
    obtain ⟨multiplier, hstationary⟩ :=
      (problem.exists_multiplier_iff_projection_fixedPoint xStar hxStarProblem hDiffAt).2 hfixed
    exact ⟨multiplier, hxStarProblem, hstationary⟩
  -- Along the converging subsequence, a nonzero projected gradient would force a short
  -- rejected trial step to satisfy the acceptance test.
  by_contra hNoInterval
  let c : ℝ := ‖K.starProjection (gradient f xStar)‖
  let δ : ℝ := c / 2
  have hunit_nonfixed :
      nearestPointProjection
          problem.feasibleSet
          ⟨xStar, hxStarProblem⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (xStar - gradient problem.objective xStar) ≠ xStar :=
    unitProjectionNonfixed_of_noProjectionFixedInterval
      problem xStar hxStarProblem hNoInterval
  have hc_pos_problem :
      0 <
        ‖(LinearMap.ker
            (Matrix.toEuclideanLin problem.constraintMatrix.transpose)).starProjection
            (gradient f xStar)‖ :=
    constraintKernelProjectionNorm_pos_of_nonfixedProjection
      problem hxStarProblem (gradient f xStar) hunit_nonfixed
  have hc_pos : 0 < c := by
    dsimp [c, K, problem]
    exact hc_pos_problem
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hproj_tendsto :
      Tendsto
        (fun k : ℕ ↦ ‖K.starProjection (gradient f (method.iterate (φ k + 1)))‖)
        atTop
        (nhds c) := by
    simpa [K, c] using
      constraintKernelProjectionNorm_tendsto_alongAccumulation
        f method h_gradientContinuousOn h_projectedTrialPath hxStar
  have hratio_eventually :
      ∀ᶠ j : ℕ in atTop,
        δ ≤
          ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖ /
            method.stepSize (φ j + 1) := by
    have hproj_lower :
        ∀ᶠ j : ℕ in atTop, δ < ‖K.starProjection (gradient f (method.iterate (φ j + 1)))‖ := by
      have hnhds : Set.Ioi δ ∈ nhds c := by
        apply Ioi_mem_nhds
        dsimp [δ]
        linarith
      exact hproj_tendsto hnhds
    filter_upwards [hproj_lower] with j hj
    have hk : 1 ≤ φ j + 1 := Nat.succ_le_succ (Nat.zero_le (φ j))
    have hratio_eq :
        ‖method.iterate (φ j + 2) - method.iterate (φ j + 1)‖ /
            method.stepSize (φ j + 1) =
          ‖K.starProjection (gradient f (method.iterate (φ j + 1)))‖ := by
      simpa [K, Nat.add_assoc] using
        stepRatio_eq_constraintKernelProjectionNorm
          f method h_projectedTrialPath hk
    rw [hratio_eq]
    exact le_of_lt hj
  rcases Filter.eventually_atTop.1 hratio_eventually with ⟨N, hN⟩
  let ψ : ℕ → ℕ := fun j : ℕ ↦ φ (j + N)
  have hψmono : StrictMono ψ := by
    intro i j hij
    exact hφ (Nat.add_lt_add_right hij N)
  have hshift : Tendsto (fun j : ℕ ↦ j + N) atTop atTop :=
    (Filter.tendsto_add_atTop_iff_nat N).2 tendsto_id
  have hxStarψ :
      Tendsto (fun j : ℕ ↦ method.iterate (ψ j + 1)) atTop (nhds xStar) := by
    change
      Tendsto
        ((fun k : ℕ ↦ method.iterate (φ k + 1)) ∘ fun j : ℕ ↦ j + N)
        atTop
        (nhds xStar)
    exact hxStar.comp hshift
  have hratio_lower :
      ∀ j : ℕ,
        δ ≤
          ‖method.iterate (ψ j + 2) - method.iterate (ψ j + 1)‖ /
            method.stepSize (ψ j + 1) := by
    intro j
    simpa [ψ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hN (j + N) (Nat.le_add_left N j)
  have hsmall_steps :=
    accumulationRatioLowerBoundForcesSmallSteps
      f method h_diffAt_feasible h_projectedTrialPath h_accepts_eq_11513
      hψmono hxStarψ hδ_pos hratio_lower
  have hε_pos : 0 < (1 - method.μ) * δ := by
    exact mul_pos (sub_pos.mpr method.mu_mem.2) hδ_pos
  obtain ⟨ρ, hρ_pos, η, hη_pos, hmodel⟩ :=
    localUniformFeasibleUpperModelNearAccumulation
      f method h_diffAt_feasible h_gradientContinuousOn
      (xStar := xStar) hε_pos
  have hnear_eventually :
      ∀ᶠ j : ℕ in atTop, ‖method.iterate (ψ j + 1) - xStar‖ < ρ := by
    have hball : Metric.ball xStar ρ ∈ nhds xStar :=
      Metric.ball_mem_nhds xStar hρ_pos
    refine Filter.mem_of_superset (hxStarψ hball) ?_
    intro z hz
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
  have hdisp_small_eventually :
      ∀ᶠ j : ℕ in atTop,
        ‖method.iterate (ψ j + 2) - method.iterate (ψ j + 1)‖ < η / 4 := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hsmall_steps.1 (η / 4) (by positivity)
    refine Filter.eventually_atTop.2 ⟨M, ?_⟩
    intro j hj
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM j hj
  have hstep_small_eventually :
      ∀ᶠ j : ℕ in atTop, method.stepSize (ψ j + 1) < method.γ := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hsmall_steps.2 method.γ method.gamma_pos
    refine Filter.eventually_atTop.2 ⟨M, ?_⟩
    intro j hj
    have hstep_pos :
        0 < method.stepSize (ψ j + 1) := by
      exact LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method (Nat.succ_le_succ (Nat.zero_le (ψ j)))
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hstep_pos.le] using hM j hj
  have h_eventually_false : ∀ᶠ j : ℕ in atTop, False := by
    filter_upwards
      [hnear_eventually, hdisp_small_eventually, hstep_small_eventually]
      with j hj_near hj_disp hj_step
    let k : ℕ := ψ j + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (ψ j))
    rcases LinearlyConstrainedQuarteringSearchMethod.previous_quartered_step_rejected (method := method) hk hj_step with
      ⟨hquarter, hαbar_eq, hαbar_rejected⟩
    let αbar : ℝ := method.trialStepAt k (method.quarteringCount k - 1)
    have hratio_pair :
        ‖method.trialPoint k αbar - method.iterate k‖ / αbar =
            ‖method.iterate (k + 1) - method.iterate k‖ / method.stepSize k ∧
          ‖method.trialPoint k αbar - method.iterate k‖ =
            (αbar / method.stepSize k) * ‖method.iterate (k + 1) - method.iterate k‖ := by
      simpa [αbar] using
        LinearlyConstrainedQuarteringSearchMethod.rejected_trial_ratio_eq f method h_projectedTrialPath hk hquarter
    have hδ_ratio :
        δ ≤ ‖method.trialPoint k αbar - method.iterate k‖ / αbar := by
      calc
        δ ≤
            ‖method.iterate (k + 1) - method.iterate k‖ /
              method.stepSize k := by
              simpa [k, Nat.add_assoc] using hratio_lower j
        _ = ‖method.trialPoint k αbar - method.iterate k‖ / αbar := by
              simpa using hratio_pair.1.symm
    have hx : method.iterate k ∈ method.feasibleSet :=
      LinearlyConstrainedQuarteringSearchMethod.iterate_mem_feasibleSet f method h_projectedTrialPath hk
    have hy : method.trialPoint k αbar ∈ method.feasibleSet := by
      rw [h_projectedTrialPath k αbar hk]
      exact
        LinearlyConstrainedQuarteringSearchMethod.projectedTrialPoint_mem_feasibleSet
          method f k αbar
    have hαbar_pos : 0 < αbar := by
      have hstep_pos : 0 < method.stepSize k := LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk
      have hαbar_eq' : αbar = 4 * method.stepSize k := by
        simpa [αbar] using hαbar_eq
      rw [hαbar_eq']
      nlinarith
    have hnorm_eq :
        ‖method.trialPoint k αbar - method.iterate k‖ =
          4 * ‖method.iterate (k + 1) - method.iterate k‖ := by
      have hstep_ne : method.stepSize k ≠ 0 := ne_of_gt (LinearlyConstrainedQuarteringSearchMethod.stepSize_pos method hk)
      have hαbar_eq' : αbar = 4 * method.stepSize k := by
        simpa [αbar] using hαbar_eq
      calc
        ‖method.trialPoint k αbar - method.iterate k‖ =
            (αbar / method.stepSize k) *
              ‖method.iterate (k + 1) - method.iterate k‖ := hratio_pair.2
        _ = ((4 * method.stepSize k) / method.stepSize k) *
              ‖method.iterate (k + 1) - method.iterate k‖ := by
              rw [hαbar_eq']
        _ = 4 * ‖method.iterate (k + 1) - method.iterate k‖ := by
              field_simp [hstep_ne]
    have hdisp_lt : ‖method.trialPoint k αbar - method.iterate k‖ < η := by
      rw [hnorm_eq]
      nlinarith
    have hmodel_bound :
        f (method.trialPoint k αbar) ≤
          f (method.iterate k) +
            inner ℝ (method.trialPoint k αbar - method.iterate k)
              (gradient f (method.iterate k)) +
              ((1 - method.μ) * δ) *
                ‖method.trialPoint k αbar - method.iterate k‖ := by
      -- The local compact-neighborhood model now applies at the subsequence base point.
      exact hmodel hx hy (by simpa [k, dist_eq_norm, norm_sub_rev] using hj_near) hdisp_lt
    have hacceptance :
        method.projectedSufficientDecrease f k αbar := by
      -- The rejected quartered step satisfies the upper model and the ratio lower bound,
      -- so it must in fact pass the acceptance test.
      exact
        LinearlyConstrainedQuarteringSearchMethod.projectedSufficientDecrease_of_upper_model
          f method h_projectedTrialPath hk hαbar_pos hmodel_bound hδ_ratio le_rfl
    have haccepted_iff :
        (1 ≤ k → method.acceptedAt k αbar) ↔
          method.projectedSufficientDecrease f k αbar :=
      h_accepts_eq_11513 k αbar
    exact hαbar_rejected ((haccepted_iff.2 hacceptance) hk)
  rcases Filter.eventually_atTop.1 h_eventually_false with ⟨M, hM⟩
  exact hM M le_rfl

end LinearlyConstrainedQuarteringSearchMethod
