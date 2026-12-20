/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Nat
public import ReasLib.Optimization.Algorithms.MethodRadiusBound

/-!
# Block restarts for the relative-scale subgradient method

Each restart applies a lower-level method for a prescribed block length
using an a priori radius estimate at the current point. The stopping index
is the first stage where the next objective value is at least `1 / e`
times the current value.

Before the stopping test is met, the values are bounded by the initial
value times `exp (-t)`. If `α` and the initial value are positive and
the minimum is at least `α` times the initial value, the stopping time
of a terminating run is at most `1 + log (1 / α)`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

public section

namespace ReasLib.Optimization.Subgradient.Restart

universe u

variable {X : Type u}

/-- The restart block length `\tilde N = ⌊(2 e / α(F)) (1 + 1 / δ)⌋`. -/
@[expose] noncomputable def blockLength (δ alphaF : ℝ) : ℕ :=
  Nat.floor ((((2 : ℝ) * Real.exp 1) / alphaF) * (1 + 1 / δ))

/-- The restart block length is the natural floor of `(2 e / α(F)) (1 + 1 / δ)`. -/
theorem blockLength_def (δ alphaF : ℝ) :
    blockLength δ alphaF =
      Nat.floor ((((2 : ℝ) * Real.exp 1) / alphaF) * (1 + 1 / δ)) :=
  rfl

/-- The objective-value threshold factor for accepting a restart step is `1 / e`. -/
@[expose] noncomputable def stoppingFactor : ℝ :=
  1 / Real.exp 1

/-- The stopping factor is the reciprocal of `exp 1`. -/
theorem stoppingFactor_def :
    stoppingFactor = 1 / Real.exp 1 :=
  rfl

/-- A restart applies the lower-level method `S` at the prescribed block length
`\tilde N` and the a priori radius estimate `(1 / γ₀(F)) f(x)` at the current point `x`. -/
@[expose] noncomputable def step
    (S : ℕ → ℝ → X) (f : X → ℝ) (δ alphaF gamma0F : ℝ) : X → X :=
  fun x ↦
    S (blockLength δ alphaF) (aPrioriRadiusEstimate f gamma0F x)

/-- Evaluating `step` at `x` applies `S_{\tilde N}` to
the a priori radius estimate `aPrioriRadiusEstimate f gamma0F x = (1 / γ₀(F)) f(x)` with
`\tilde N = blockLength δ alphaF`. -/
theorem step_apply
    (S : ℕ → ℝ → X) (f : X → ℝ) (δ alphaF gamma0F : ℝ) (x : X) :
    step S f δ alphaF gamma0F x =
      S (blockLength δ alphaF) (aPrioriRadiusEstimate f gamma0F x) :=
  rfl

/-- The restart trajectory `\hat x_t` starts at `x0` and applies the restart map `t` times. -/
@[expose] noncomputable def iterate
    (S : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ alphaF gamma0F : ℝ) : ℕ → X :=
  fun t ↦ (step S f δ alphaF gamma0F)^[t] x0

/-- The canonical iterate sequence starts at the prescribed initial point `x₀`. -/
@[simp] theorem iterate_zero
    (S : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ alphaF gamma0F : ℝ) :
    iterate S f x0 δ alphaF gamma0F 0 = x0 :=
  rfl

/-- The next point of the restart trajectory is the restart map applied to the current point. -/
theorem iterate_succ
    (S : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ alphaF gamma0F : ℝ) (t : ℕ) :
    iterate S f x0 δ alphaF gamma0F (t + 1) =
      step S f δ alphaF gamma0F
        (iterate S f x0 δ alphaF gamma0F t) := by
  simpa [iterate] using
    Function.iterate_succ_apply' (step S f δ alphaF gamma0F) t x0

/-- Stage `t` is accepted when `f(\hat x_{t+1}) ≥ (1 / e) f(\hat x_t)`. -/
@[expose] def stoppingCriterion
    (S : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ alphaF gamma0F : ℝ) (t : ℕ) : Prop :=
  f (iterate S f x0 δ alphaF gamma0F (t + 1)) ≥
    stoppingFactor *
      f (iterate S f x0 δ alphaF gamma0F t)

/-- The restart trajectory terminates when some stage satisfies the acceptance test
`f(\hat x_{t+1}) ≥ (1 / e) f(\hat x_t)`. -/
@[expose] def Terminates
    (S : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ alphaF gamma0F : ℝ) : Prop :=
  ∃ t : ℕ, stoppingCriterion S f x0 δ alphaF gamma0F t

/-- The first stopping index `s` is the least stage satisfying the restart acceptance test. -/
@[expose] noncomputable def stoppingIndex
    {S : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ alphaF gamma0F : ℝ}
    (hTerminate : Terminates S f x0 δ alphaF gamma0F) : ℕ := by
  classical
  exact Nat.find (p := stoppingCriterion S f x0 δ alphaF gamma0F) hTerminate

/-- The first stopping index is least with respect to the stopping predicate. -/
theorem stoppingIndex_isLeast
    {S : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ alphaF gamma0F : ℝ}
    (hTerminate : Terminates S f x0 δ alphaF gamma0F) :
    IsLeast
      {t : ℕ | stoppingCriterion S f x0 δ alphaF gamma0F t}
      (stoppingIndex hTerminate) := by
  classical
  exact Nat.isLeast_find (p := stoppingCriterion S f x0 δ alphaF gamma0F) hTerminate

/-- The stopping test succeeds at the first accepted step. -/
theorem stoppingIndex_spec
    {S : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ alphaF gamma0F : ℝ}
    (hTerminate : Terminates S f x0 δ alphaF gamma0F) :
    f (iterate S f x0 δ alphaF gamma0F (stoppingIndex hTerminate + 1)) ≥
      stoppingFactor *
        f (iterate S f x0 δ alphaF gamma0F (stoppingIndex hTerminate)) := by
  simpa [stoppingCriterion] using
    (stoppingIndex_isLeast hTerminate).1

/-- The stopping test fails at every earlier step. -/
theorem stoppingIndex_min
    {S : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ alphaF gamma0F : ℝ}
    (hTerminate : Terminates S f x0 δ alphaF gamma0F)
    {t : ℕ} (ht : t < stoppingIndex hTerminate) :
    f (iterate S f x0 δ alphaF gamma0F (t + 1)) <
      stoppingFactor *
        f (iterate S f x0 δ alphaF gamma0F t) := by
  exact lt_of_not_ge fun hStop ↦
    (not_le_of_gt ht)
      ((stoppingIndex_isLeast hTerminate).2
        (by simpa [stoppingCriterion] using hStop))

/-- The stopping time `T` is one more than the first stopping index `s`. -/
@[expose] noncomputable def stoppingTime
    {S : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ alphaF gamma0F : ℝ}
    (hTerminate : Terminates S f x0 δ alphaF gamma0F) : ℕ :=
  stoppingIndex hTerminate + 1

/-- At the stopping time `T`, the acceptance inequality
`f(\hat x_T) ≥ (1 / e) f(\hat x_{T-1})` holds. -/
theorem stoppingTime_spec
    {S : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ alphaF gamma0F : ℝ}
    (hTerminate : Terminates S f x0 δ alphaF gamma0F) :
    f (iterate S f x0 δ alphaF gamma0F (stoppingTime hTerminate)) ≥
      stoppingFactor *
        f (iterate S f x0 δ alphaF gamma0F (stoppingTime hTerminate - 1)) := by
  simpa [stoppingTime, Nat.add_sub_cancel] using
    stoppingIndex_spec hTerminate

section

variable {f : X → ℝ} {S : ℕ → ℝ → X} {x0 xStar : X} {δ alphaF gamma0F : ℝ}
variable (hTerminate : Terminates S f x0 δ alphaF gamma0F)

/-- For a terminating restart trajectory, the objective at any stage `t` through the first
accepted index is at most `exp (-t)` times its initial value. Each earlier failed test gives
one factor of `1 / e`. -/
theorem value_le_exp_neg_until_stoppingIndex :
    ∀ ⦃t : ℕ⦄, t ≤ stoppingIndex hTerminate →
      f (iterate S f x0 δ alphaF gamma0F t) ≤
        Real.exp (-(t : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0) := by
  intro t ht
  induction t with
  | zero =>
      -- The geometric bound is exact at the initial iterate.
      simp
  | succ t ih =>
      -- Each preterminal stage fails the acceptance test, so one more factor `e⁻¹` is gained.
      have ht_lt : t < stoppingIndex hTerminate := Nat.lt_of_succ_le ht
      have hfail :
          f (iterate S f x0 δ alphaF gamma0F (t + 1)) <
            stoppingFactor * f (iterate S f x0 δ alphaF gamma0F t) :=
        stoppingIndex_min hTerminate ht_lt
      have hprev :
          f (iterate S f x0 δ alphaF gamma0F t) ≤
            Real.exp (-(t : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0) :=
        ih (Nat.le_of_lt ht_lt)
      have hfactor_nonneg : 0 ≤ stoppingFactor := by
        rw [stoppingFactor_def]
        exact one_div_nonneg.mpr (Real.exp_nonneg _)
      have hstep :
          f (iterate S f x0 δ alphaF gamma0F (t + 1)) ≤
            stoppingFactor *
              (Real.exp (-(t : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0)) := by
        exact (le_of_lt hfail).trans (mul_le_mul_of_nonneg_left hprev hfactor_nonneg)
      calc
        f (iterate S f x0 δ alphaF gamma0F (t + 1))
            ≤ stoppingFactor *
              (Real.exp (-(t : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0)) := hstep
        _ = Real.exp (-((t + 1 : ℕ) : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0) := by
              calc
                stoppingFactor *
                    (Real.exp (-(t : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0))
                    = ((1 / Real.exp 1) * Real.exp (-(t : ℝ))) *
                        f (iterate S f x0 δ alphaF gamma0F 0) := by
                        rw [stoppingFactor_def, ← mul_assoc]
                _ = (Real.exp (-1) * Real.exp (-(t : ℝ))) * f (iterate S f x0 δ alphaF gamma0F 0) := by
                      simp [Real.exp_neg, one_div]
                _ = Real.exp ((-1 : ℝ) + -(t : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0) := by
                      rw [← Real.exp_add]
                _ = Real.exp (-((t + 1 : ℕ) : ℝ)) * f (iterate S f x0 δ alphaF gamma0F 0) := by
                      simp [Nat.cast_add, add_comm]

/-- If `alphaF` and the initial objective value are positive and a global minimizer has
value at least `alphaF * f x0`, the first accepted index `s` satisfies
`exp s ≤ 1 / alphaF`. -/
theorem exp_stoppingIndex_le_inv_alpha
    (hAlphaF_pos : 0 < alphaF)
    (hInitialValue_pos : 0 < f x0)
    (hxStar : IsMinOn f Set.univ xStar)
    (hOptimalValue_lower : alphaF * f x0 ≤ f xStar) :
    Real.exp (stoppingIndex hTerminate : ℝ) ≤ 1 / alphaF := by
  -- The global minimizer bounds the preterminal restart value from below.
  have hs_lower :
      f xStar ≤ f (iterate S f x0 δ alphaF gamma0F (stoppingIndex hTerminate)) :=
    (isMinOn_univ_iff.mp hxStar)
      (iterate S f x0 δ alphaF gamma0F (stoppingIndex hTerminate))
  -- The failed-stage contraction controls the same preterminal value from above.
  have hs_decay :
      f (iterate S f x0 δ alphaF gamma0F (stoppingIndex hTerminate)) ≤
        Real.exp (-(stoppingIndex hTerminate : ℝ)) * f x0 := by
    simpa only [iterate_zero] using
      (value_le_exp_neg_until_stoppingIndex
        (hTerminate := hTerminate) (t := stoppingIndex hTerminate) le_rfl)
  have hcomparison :
      alphaF * f x0 ≤ Real.exp (-(stoppingIndex hTerminate : ℝ)) * f x0 :=
    hOptimalValue_lower.trans (hs_lower.trans hs_decay)
  have halpha_le_exp_neg :
      alphaF ≤ Real.exp (-(stoppingIndex hTerminate : ℝ)) :=
    le_of_mul_le_mul_right hcomparison hInitialValue_pos
  -- Multiplying by `exp s` cancels the decay factor and isolates the stopping index.
  have hexp_mul_le_one :
      Real.exp (stoppingIndex hTerminate : ℝ) * alphaF ≤ 1 := by
    have hmul :
        Real.exp (stoppingIndex hTerminate : ℝ) * alphaF ≤
          Real.exp (stoppingIndex hTerminate : ℝ) *
            Real.exp (-(stoppingIndex hTerminate : ℝ)) :=
      mul_le_mul_of_nonneg_left halpha_le_exp_neg (Real.exp_nonneg _)
    calc
      Real.exp (stoppingIndex hTerminate : ℝ) * alphaF ≤
          Real.exp (stoppingIndex hTerminate : ℝ) *
            Real.exp (-(stoppingIndex hTerminate : ℝ)) := hmul
      _ = Real.exp ((stoppingIndex hTerminate : ℝ) +
            -(stoppingIndex hTerminate : ℝ)) := by
            rw [← Real.exp_add]
      _ = 1 := by
            simp
  exact (le_div_iff₀ hAlphaF_pos).2 hexp_mul_le_one

/-- If `alphaF` and the initial objective value are positive and a global minimizer has
value at least `alphaF * f x0`, the stopping time is at most `1 + log (1 / alphaF)`. -/
theorem stoppingTime_le
    (hAlphaF_pos : 0 < alphaF)
    (hInitialValue_pos : 0 < f x0)
    (hxStar : IsMinOn f Set.univ xStar)
    (hOptimalValue_lower : alphaF * f x0 ≤ f xStar) :
    (stoppingTime hTerminate : ℝ) ≤ 1 + Real.log (1 / alphaF) := by
  -- The scalar helper gives the exponential bound needed for the logarithm step.
  have hs_le_log :
      (stoppingIndex hTerminate : ℝ) ≤ Real.log (1 / alphaF) :=
    (Real.le_log_iff_exp_le (one_div_pos.mpr hAlphaF_pos)).2
      (exp_stoppingIndex_le_inv_alpha
        (hTerminate := hTerminate) hAlphaF_pos hInitialValue_pos hxStar hOptimalValue_lower)
  -- Rewriting the stopping time as `T = s + 1` finishes the estimate.
  simpa only [stoppingTime, Nat.cast_add, Nat.cast_one, add_comm] using
    add_le_add_right hs_le_log 1

end

end ReasLib.Optimization.Subgradient.Restart

end
