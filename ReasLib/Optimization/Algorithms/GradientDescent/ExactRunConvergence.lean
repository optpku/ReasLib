/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.ExactRun
public import ReasLib.Optimization.LineSearch.QuadraticModel
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Global convergence alternatives for exact steepest descent

For a twice continuously differentiable objective with Hessian norm bounded
by `M`, each step before termination decreases the objective by at least
`‖∇ f(xₖ)‖² / (2 max M 1)`. The run either reaches the prescribed
gradient tolerance, drives the objective to negative infinity, or has
gradients tending to zero. The alternatives are also stated using the
gradient data recorded by the run.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

open Filter InnerProductSpace

namespace GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {ε : ℝ} {x₀ : E} {x g d : ℕ → E} {α : ℕ → ℝ}

/-- If no iterate meets the stopping tolerance, every step minimizes the profile on the
nonnegative ray along the steepest-descent direction and follows the canonical update. -/
private theorem stepData_of_forall_notStopped
    (hMethod : IsExactRun f ε x₀ x g d α)
    (hNotStopped : ∀ k : ℕ, ε < ‖gradient f (x k)‖) :
    ∀ k : ℕ,
      IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) ∧
        x (k + 1) = update f (α k) (x k) := by
  intro k
  -- Translate the nonstopping condition from `gradient f` to the recorded gradient data `g`.
  have hk : ε < ‖g k‖ := by
    simpa [hMethod.gradient_eq k] using hNotStopped k
  exact
    ⟨hMethod.exactLineSearch_direction hk,
      hMethod.next_eq_update hk⟩

/-- If the gradient sequence fails to converge to zero, its norms frequently exceed or equal
some fixed positive threshold. -/
private theorem frequently_gradientNorm_ge_of_not_tendsto_zero
    (hNot : ¬ Tendsto (gradient f ∘ x) atTop (nhds 0)) :
    ∃ ε > 0, ∃ᶠ k : ℕ in atTop, ε ≤ ‖gradient f (x k)‖ := by
  -- Failure of vector convergence to `0` forces failure of norm convergence to `0`.
  have hNotNorm :
      ¬ Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (nhds (0 : ℝ)) := by
    intro hNorm
    apply hNot
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  rw [Metric.tendsto_nhds] at hNotNorm
  push Not at hNotNorm
  rcases hNotNorm with ⟨ε, hε, hFreq⟩
  refine ⟨ε, hε, ?_⟩
  exact hFreq.mono fun k hk ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk

/-- For a twice continuously differentiable objective with global Hessian norm bound `M`,
the trial step `1 / max M 1` along the negative gradient decreases the objective by at
least `1 / (2 * max M 1)` times the squared gradient norm. -/
private theorem trialDecrease_of_hessian_norm_le
    (M : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hHessianBound : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ M) :
    ∀ k : ℕ,
      f (x k) - f (x k + (1 / max M 1) • direction f (x k)) ≥
        (1 / (2 * max M 1)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
  let Mbar : ℝ := max M 1
  have hMbar_pos : 0 < Mbar := by
    exact lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hMbar_nonneg : 0 ≤ Mbar := hMbar_pos.le
  have hHessianBound' : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ Mbar := fun y ↦
    le_trans (hHessianBound y) (le_max_left M 1)
  intro k
  have hModel :
      LineSearch.profile f (x k) (direction f (x k)) (1 / Mbar) ≤
        LineSearch.profile f (x k) (direction f (x k)) 0 +
          (1 / Mbar) *
            inner ℝ (gradient f (x k)) (direction f (x k)) +
          (Mbar / 2) * (1 / Mbar) ^ (2 : ℕ) *
            ‖direction f (x k)‖ ^ (2 : ℕ) := by
    -- Apply the global quadratic model to the steepest-descent ray.
    simpa [Mbar] using
      LineSearch.profile_upper_bound_of_hessian_norm_le
        Mbar hMbar_nonneg hC2 hHessianBound' (x k) (direction f (x k)) (1 / Mbar)
  have hModel' :
      f (x k + (1 / Mbar) • direction f (x k)) ≤
        f (x k) +
          (1 / Mbar) *
            inner ℝ (gradient f (x k)) (direction f (x k)) +
          (Mbar / 2) * (1 / Mbar) ^ (2 : ℕ) *
            ‖direction f (x k)‖ ^ (2 : ℕ) := by
    rw [LineSearch.profile_zero, LineSearch.profile_apply] at hModel
    exact hModel
  have hInner :
      inner ℝ (gradient f (x k)) (direction f (x k)) =
        -(‖gradient f (x k)‖ ^ (2 : ℕ)) := by
    -- The steepest-descent direction is the negative gradient.
    simp [direction]
  have hNorm :
      ‖direction f (x k)‖ ^ (2 : ℕ) =
        ‖gradient f (x k)‖ ^ (2 : ℕ) := by
    -- Negation preserves the norm.
    simp [direction]
  have hTrialEval :
      f (x k + (1 / Mbar) • direction f (x k)) ≤
        f (x k) - (1 / (2 * Mbar)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
    rw [hInner, hNorm] at hModel'
    have hMbar_ne : Mbar ≠ 0 := ne_of_gt hMbar_pos
    have hRewrite :
        f (x k) + 1 / Mbar * -‖gradient f (x k)‖ ^ (2 : ℕ) +
            Mbar / 2 * (1 / Mbar) ^ (2 : ℕ) * ‖gradient f (x k)‖ ^ (2 : ℕ) =
          f (x k) - (1 / (2 * Mbar)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
      field_simp [hMbar_ne]
      ring
    rw [hRewrite] at hModel'
    exact hModel'
  nlinarith [hTrialEval]

/-- For an exact steepest-descent run whose gradient norms all exceed the stopping tolerance,
a global Hessian operator-norm bound `M` on a twice continuously differentiable objective
ensures each step decreases the objective by at least `1 / (2 * max M 1)` times the
squared gradient norm. -/
theorem IsExactRun.stepDecrease_of_hessian_norm_le
    (hMethod : IsExactRun f ε x₀ x g d α)
    (M : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hHessianBound : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ M)
    (hNotStopped : ∀ k : ℕ, ε < ‖gradient f (x k)‖) :
    ∀ k : ℕ,
      f (x k) - f (x (k + 1)) ≥
        (1 / (2 * max M 1)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
  intro k
  let Mbar : ℝ := max M 1
  have hStepData :=
    stepData_of_forall_notStopped hMethod hNotStopped k
  rcases hStepData with ⟨hExact, hNext⟩
  have hTrialStep :
      f (x k) - f (x k + (1 / Mbar) • direction f (x k)) ≥
        (1 / (2 * Mbar)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
    -- First compare with the explicit admissible trial step.
    simpa [Mbar] using
      trialDecrease_of_hessian_norm_le
        (x := x) M hC2 hHessianBound k
  have hOpt :
      LineSearch.profile f (x k) (direction f (x k)) (α k) ≤
        LineSearch.profile f (x k) (direction f (x k)) (1 / Mbar) := by
    -- Exact line search does at least as well as the fixed trial step.
    have hMbar_pos : 0 < Mbar := by
      exact lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    exact hExact.optimal (by positivity)
  have hActualLeTrial :
      f (x (k + 1)) ≤
        f (x k + (1 / Mbar) • direction f (x k)) := by
    -- Rewrite the exact-line-search value back to the next iterate.
    simpa only [hNext, update_apply, LineSearch.profile_apply] using hOpt
  have hCompare :
      f (x k) - f (x (k + 1)) ≥
        f (x k) - f (x k + (1 / Mbar) • direction f (x k)) := by
    linarith
  have hGoal :
      f (x k) - f (x (k + 1)) ≥
        (1 / (2 * Mbar)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
    linarith [hCompare, hTrialStep]
  simpa [Mbar] using hGoal

/-- For an exact steepest-descent run on a real Hilbert space with a twice continuously
differentiable objective and a global Hessian operator-norm bound, some iterate meets
the stopping tolerance, the objective values tend to negative infinity, or the gradient
vectors tend to zero. -/
theorem IsExactRun.globalConvergence
    (hMethod : IsExactRun f ε x₀ x g d α)
    (M : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hHessianBound : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ M) :
    (∃ k : ℕ, ‖gradient f (x k)‖ ≤ ε) ∨
      Tendsto (f ∘ x) atTop atBot ∨
      Tendsto (gradient f ∘ x) atTop (nhds 0) := by
  by_cases hStop : ∃ k : ℕ, ‖gradient f (x k)‖ ≤ ε
  · -- The theorem's stopping alternative is already available.
    exact Or.inl hStop
  · -- Without finite termination, every exact step satisfies the decrease estimate.
    have hNotStopped : ∀ k : ℕ, ε < ‖gradient f (x k)‖ := by
      intro k
      by_contra hk
      exact hStop ⟨k, le_of_not_gt hk⟩
    have hStepDecrease :
        ∀ k : ℕ,
          f (x k) - f (x (k + 1)) ≥
            (1 / (2 * max M 1)) * ‖gradient f (x k)‖ ^ (2 : ℕ) :=
      hMethod.stepDecrease_of_hessian_norm_le M hC2 hHessianBound hNotStopped
    have hObjectiveAntitone : Antitone (fun k : ℕ ↦ f (x k)) := by
      refine antitone_nat_of_succ_le fun k ↦ ?_
      have hNonneg :
          0 ≤ (1 / (2 * max M 1)) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
        positivity
      have hStep := hStepDecrease k
      linarith
    by_cases hGradTendsto : Tendsto (gradient f ∘ x) atTop (nhds 0)
    · exact Or.inr <| Or.inr hGradTendsto
    · obtain ⟨δ, hδ, hFreq⟩ := frequently_gradientNorm_ge_of_not_tendsto_zero hGradTendsto
      let drop : ℝ := (1 / (2 * max M 1)) * δ ^ (2 : ℕ)
      have hDropPos : 0 < drop := by
        positivity
      obtain ⟨φ, hφmono, hφfreq⟩ := extraction_of_frequently_atTop hFreq
      have hDropAtLargeGradient :
          ∀ n : ℕ, f (x (φ n)) - f (x (φ n + 1)) ≥ drop := by
        intro n
        have hStep := hStepDecrease (φ n)
        have hSq : δ ^ (2 : ℕ) ≤ ‖gradient f (x (φ n))‖ ^ (2 : ℕ) := by
          nlinarith [hδ, hφfreq n, norm_nonneg (gradient f (x (φ n)))]
        have hCoefNonneg : 0 ≤ 1 / (2 * max M 1) := by positivity
        dsimp [drop]
        nlinarith
      have hSubsequenceDrop :
          ∀ n : ℕ, f (x (φ n + 1)) ≤ f (x 0) - (((n + 1 : ℕ) : ℝ) * drop) := by
        intro n
        induction n with
        | zero =>
            have hMono0 : f (x (φ 0)) ≤ f (x 0) := hObjectiveAntitone (Nat.zero_le _)
            have hStep0 := hDropAtLargeGradient 0
            have hStep0' : f (x (φ 0 + 1)) ≤ f (x (φ 0)) - drop := by
              linarith
            have hGoal :
                f (x (φ 0)) - drop ≤ f (x 0) - (((0 + 1 : ℕ) : ℝ) * drop) := by
              norm_num
              linarith
            exact le_trans hStep0' hGoal
        | succ n ih =>
            have hMono :
                f (x (φ (n + 1))) ≤ f (x (φ n + 1)) := by
              exact hObjectiveAntitone (Nat.succ_le_of_lt (hφmono (Nat.lt_succ_self n)))
            have hStep := hDropAtLargeGradient (n + 1)
            have hStep' : f (x (φ (n + 1) + 1)) ≤ f (x (φ (n + 1))) - drop := by
              linarith
            have hMono' : f (x (φ (n + 1))) - drop ≤ f (x (φ n + 1)) - drop := by
              linarith
            have hGoal :
                f (x (φ n + 1)) - drop ≤
                  f (x 0) - (((n + 1 + 1 : ℕ) : ℝ) * drop) := by
              have hGoal' := sub_le_sub_right ih drop
              have hCast :
                  (((n + 1 + 1 : ℕ) : ℝ) * drop) =
                    (((n + 1 : ℕ) : ℝ) * drop) + drop := by
                norm_num [Nat.cast_add, add_mul, mul_add]
              rw [hCast]
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hGoal'
            exact le_trans hStep' (le_trans hMono' hGoal)
      have hAtBot' : Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot := by
        rw [tendsto_atTop_atBot_iff_of_antitone hObjectiveAntitone]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt ((f (x 0) - b) / drop)
        refine ⟨φ N + 1, ?_⟩
        have hNReal : ((f (x 0) - b) / drop) < (N : ℝ) := by
          exact_mod_cast hN
        have hBoundN : f (x 0) - b < (N : ℝ) * drop := by
          exact (div_lt_iff₀ hDropPos).mp hNReal
        have hBound : f (x 0) - (((N + 1 : ℕ) : ℝ) * drop) ≤ b := by
          have hTail :
              f (x 0) - (((N + 1 : ℕ) : ℝ) * drop) ≤ f (x 0) - (N : ℝ) * drop := by
            calc
              f (x 0) - (((N + 1 : ℕ) : ℝ) * drop)
                  = f (x 0) - ((N : ℝ) * drop + drop) := by
                      norm_num [Nat.cast_add, add_mul, mul_add]
              _ ≤ f (x 0) - (N : ℝ) * drop := by
                    linarith
          have hHead : f (x 0) - (N : ℝ) * drop < b := by
            nlinarith
          exact le_trans hTail hHead.le
        exact le_trans (hSubsequenceDrop N) hBound
      exact Or.inr <| Or.inl <| by
        change Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot
        exact hAtBot'

/-- For an exact steepest-descent run on a twice continuously differentiable objective with
globally bounded Hessian operator norm, some recorded gradient meets the stopping
tolerance, the objective values tend to negative infinity, or the recorded gradients
tend to zero. -/
theorem IsExactRun.globalConvergence_recordedGradient
    (hMethod : IsExactRun f ε x₀ x g d α)
    (M : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hHessianBound : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ M) :
    (∃ k : ℕ, ‖g k‖ ≤ ε) ∨
      Tendsto (f ∘ x) atTop atBot ∨
      Tendsto g atTop (nhds 0) := by
  have hg : gradient f ∘ x = g := by
    funext k
    exact hMethod.gradient_eq k
  rcases
      hMethod.globalConvergence M hC2 hHessianBound with
    hStop | hUnbounded | hGradient
  · left
    rcases hStop with ⟨k, hk⟩
    exact ⟨k, by simpa [hMethod.gradient_eq k] using hk⟩
  · right
    exact Or.inl hUnbounded
  · right
    exact Or.inr <| by simpa [hg] using hGradient

end GradientDescent
