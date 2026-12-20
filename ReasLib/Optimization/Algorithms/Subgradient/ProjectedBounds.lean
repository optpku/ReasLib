/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ConstrainedProblem
public import ReasLib.Optimization.Algorithms.Subgradient.Projected
public import ReasLib.Optimization.Algorithms.Subgradient.FundamentalInequality
public import Mathlib.Tactic.Linarith

/-!
# Finite-horizon bounds for projected subgradient iterates

For nonnegative step sizes, summing the one-step inequalities bounds the
step-size-weighted objective gaps plus half the terminal squared distance to
a minimizer. The upper bound is half the initial squared distance plus half
the sum of squared step lengths. Discarding the terminal distance gives a
bound on the weighted gaps alone.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

universe u

open InnerProductSpace (toDualMap)
noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f : E → EReal) (C XStar : Set E) (fOpt : ℝ)
variable (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
variable (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)

-- Local declaration justification (source-local notation): preserve the source trajectory shorthand in this proof module.
local notation "x[" k "]" =>
  projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t x0 k
-- Local declaration justification (source-local notation): preserve the source iterate shorthand in this proof module.
local notation "x̄" =>
  projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t x0
-- Local declaration justification (source-local notation): preserve indexed iterate syntax used by the theorem statements.
local notation "x̄[" k "]" => x̄ k

@[expose] public section

/-- The finite-horizon weighted objective-gap bound retaining the terminal squared-distance remainder. -/
-- The estimate is obtained by induction, combining the one-step inequality at each index and
-- splitting finite sums with `Finset.sum_range_succ`.
theorem projected_subgradient_weighted_gap_sum_with_remainder_le
    (h_subgrad :
      ∀ k,
        toDualMap ℝ E (g k (x[k])) ∈ ∂ₛf(x̄[k]))
    (h_stepsize_nonneg : ∀ n, 0 ≤ t n)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f x̄[n]).toReal - fOpt)) +
        (1 / 2 : ℝ) * ‖x̄[k + 1] - xStar‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ 2 +
        (1 / 2 : ℝ) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ 2 * ‖g n (x[n])‖ ^ 2) := by
  induction k with
  | zero =>
      have hstep :=
        projected_subgradient_method_fundamental_inequality
          h_problem h_subgrad hxStar 0 (h_stepsize_nonneg 0)
      have hbase :
          t 0 * ((f x̄[0]).toReal - fOpt) + (1 / 2 : ℝ) * ‖x̄[1] - xStar‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖x̄[0] - xStar‖ ^ 2 +
              (1 / 2 : ℝ) * ((t 0) ^ 2 * ‖g 0 (x[0])‖ ^ 2) := by
        nlinarith
      simpa [projected_subgradient_method_zero] using hbase
  | succ k ih =>
      have hstep :=
        projected_subgradient_method_fundamental_inequality
          h_problem h_subgrad hxStar (k + 1)
          (h_stepsize_nonneg (k + 1))
      have hstep' :
          t (k + 1) * ((f x̄[k + 1]).toReal - fOpt) +
              (1 / 2 : ℝ) * ‖x̄[k + 2] - xStar‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖x̄[k + 1] - xStar‖ ^ 2 +
              (1 / 2 : ℝ) * ((t (k + 1)) ^ 2 * ‖g (k + 1) (x[k + 1])‖ ^ 2) := by
        nlinarith
      calc
        Finset.sum (Finset.range (k + 2)) (fun n ↦ t n * ((f x̄[n]).toReal - fOpt)) +
            (1 / 2 : ℝ) * ‖x̄[k + 2] - xStar‖ ^ 2 =
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f x̄[n]).toReal - fOpt)) +
            (t (k + 1) * ((f x̄[k + 1]).toReal - fOpt) +
              (1 / 2 : ℝ) * ‖x̄[k + 2] - xStar‖ ^ 2) := by
            rw [Finset.sum_range_succ]
            ring
        _ ≤ (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ 2 +
            ((1 / 2 : ℝ) *
                Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ 2 * ‖g n (x[n])‖ ^ 2) +
              (1 / 2 : ℝ) * ((t (k + 1)) ^ 2 * ‖g (k + 1) (x[k + 1])‖ ^ 2)) := by
            nlinarith [ih, hstep']
        _ = (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ 2 +
            (1 / 2 : ℝ) *
              Finset.sum (Finset.range (k + 2)) (fun n ↦ (t n) ^ 2 * ‖g n (x[n])‖ ^ 2) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
            ring_nf


/-- The finite-horizon weighted objective-gap estimate for projected subgradient iterates. -/
-- The terminal nonnegative squared-distance remainder is dropped from the stronger bound. 
theorem projected_subgradient_method_weighted_objective_gap_sum_le
    (h_subgrad :
      ∀ k,
        toDualMap ℝ E (g k (x[k])) ∈ ∂ₛf(x̄[k]))
    (h_stepsize_nonneg : ∀ n, 0 ≤ t n)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f x̄[n]).toReal - fOpt)) ≤
      (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ 2 +
        (1 / 2 : ℝ) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ 2 * ‖g n (x[n])‖ ^ 2) := by
  have haux :=
    projected_subgradient_weighted_gap_sum_with_remainder_le
      f C XStar fOpt h_problem g t x0 h_subgrad h_stepsize_nonneg hxStar k
  have hremainder_nonneg :
      0 ≤ (1 / 2 : ℝ) * ‖x̄[k + 1] - xStar‖ ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg ‖x̄[k + 1] - xStar‖)
    norm_num
  nlinarith

end

end
