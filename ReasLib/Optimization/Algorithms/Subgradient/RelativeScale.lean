/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.MethodRadiusBound
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Nat
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Real.Sqrt

/-!
# Relative-scale subgradient method

The method runs a fixed-length subgradient solver at a radius estimated from
the current objective value. It stops at the first block whose new value is
at least `1 / √e` times the preceding value. The analysis gives exponential
decay before stopping and bounds the number of blocks and total lower-level
steps. Under the final-block accuracy hypotheses the terminal value is at
most `1 + δ` times the optimum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 7.
-/

@[expose] public section

noncomputable section

universe u

namespace ReasLib.Optimization.RelativeScaleSubgradient

/-- The relative-scale subgradient block length is the natural floor
of `(e / α²) (1 + 1 / δ)²`. -/
def blockLength (δ α : ℝ) : ℕ :=
  Nat.floor (((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ))

/-- The block length unfolds to the natural floor of `(e / α²) (1 + 1 / δ)²`. -/
theorem blockLength_def (δ α : ℝ) :
    blockLength δ α =
      Nat.floor (((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ)) :=
  rfl

/-- The relative-scale subgradient stopping threshold is `1 / √e`. -/
def stoppingFactor : ℝ :=
  1 / Real.sqrt (Real.exp 1)

/-- The stopping factor unfolds to the reciprocal of the square root of `e`. -/
theorem stoppingFactor_def :
    stoppingFactor = 1 / Real.sqrt (Real.exp 1) :=
  rfl

/-- A relative-scale subgradient update applies the block solver `G` at the block length
and the a priori radius `f x / γ0` of the current state `x`. -/
def step
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (δ α γ0 : ℝ) : X → X :=
  fun x ↦
    G (blockLength δ α) (aPrioriRadiusEstimate f γ0 x)

/-- At `x`, the update evaluates `G` at the block length for `δ` and `α` and at
the a priori radius `aPrioriRadiusEstimate f γ0 x`. -/
theorem step_apply
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (δ α γ0 : ℝ) (x : X) :
    step G f δ α γ0 x =
      G (blockLength δ α) (aPrioriRadiusEstimate f γ0 x) :=
  rfl

/-- The relative-scale subgradient trajectory starting at `x0` applies the update
map `t` times at stage `t`. -/
def iterate
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) : ℕ → X :=
  fun t ↦ (step G f δ α γ0)^[t] x0

/-- The relative-scale subgradient trajectory starts at the prescribed point `x0`. -/
@[simp] theorem iterate_zero
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) :
    iterate G f x0 δ α γ0 0 = x0 :=
  rfl

/-- The next stage of the relative-scale subgradient trajectory applies the update
map to the current stage. -/
theorem iterate_succ
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) (t : ℕ) :
    iterate G f x0 δ α γ0 (t + 1) =
      step G f δ α γ0
        (iterate G f x0 δ α γ0 t) := by
  simpa [iterate] using
    Function.iterate_succ_apply' (step G f δ α γ0) t x0

/-- A stage `t` passes the stopping test when the next objective value is at
least `1 / √e` times the current objective value. -/
def stoppingCriterion
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) (t : ℕ) : Prop :=
  f (iterate G f x0 δ α γ0 (t + 1)) ≥
    stoppingFactor *
      f (iterate G f x0 δ α γ0 t)

/-- The trajectory terminates if some stage satisfies the stopping comparison
`f (iterate G f x0 δ α γ0 (t + 1)) ≥ stoppingFactor * f (iterate G f x0 δ α γ0 t)`. -/
def Terminates
    {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) : Prop :=
  ∃ t : ℕ, stoppingCriterion G f x0 δ α γ0 t

/-- Given a stage satisfying the stopping test, the first stopping index `s`
is the least such stage. -/
noncomputable def stoppingIndex
    {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) : ℕ := by
  classical
  exact Nat.find (hTerminate : ∃ t, stoppingCriterion G f x0 δ α γ0 t)

/-- The first stopping index is the least element of the set of stages
satisfying the stopping criterion. -/
theorem stoppingIndex_isLeast
    {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) :
    IsLeast
      {t : ℕ | stoppingCriterion G f x0 δ α γ0 t}
      (stoppingIndex hTerminate) := by
  classical
  simpa [stoppingIndex] using
    Nat.isLeast_find (hTerminate : ∃ t, stoppingCriterion G f x0 δ α γ0 t)

/-- At the first stopping index, the next objective value is at least
`1 / √e` times the current objective value. -/
theorem stoppingIndex_spec
    {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) :
    f (iterate G f x0 δ α γ0
      (stoppingIndex hTerminate + 1)) ≥
      stoppingFactor *
        f (iterate G f x0 δ α γ0
          (stoppingIndex hTerminate)) := by
  simpa [stoppingCriterion] using
    (stoppingIndex_isLeast hTerminate).1

/-- At each stage before the first stopping index, the next objective value is
strictly less than `1 / √e` times the current objective value. -/
theorem stoppingIndex_min
    {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0)
    {t : ℕ} (ht : t < stoppingIndex hTerminate) :
    f (iterate G f x0 δ α γ0 (t + 1)) <
      stoppingFactor *
        f (iterate G f x0 δ α γ0 t) := by
  exact lt_of_not_ge fun hStop ↦
    (not_le_of_gt ht)
      ((stoppingIndex_isLeast hTerminate).2
        (by simpa [stoppingCriterion] using hStop))

/-- The stopping time `T` counts updates through the first accepted stage `s`
and is defined by `T = s + 1`. -/
def stoppingTime
    {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) : ℕ :=
  stoppingIndex hTerminate + 1

/-- At the stopping time, the objective value is at least `1 / √e` times
the objective value at the preceding stage. -/
theorem stoppingTime_spec
    {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) :
    f (iterate G f x0 δ α γ0
      (stoppingTime hTerminate)) ≥
      stoppingFactor *
        f (iterate G f x0 δ α γ0
          (stoppingIndex hTerminate)) := by
  simpa [stoppingTime] using
    stoppingIndex_spec hTerminate

/-- For positive `α` and `δ`, the natural floor of `1 / (α⁴ * δ²)` gives a stage
whose inverse-square-root coefficient is at most `δ`. -/
private lemma chosen_coefficient_le_delta
    (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    1 / (α ^ (2 : ℕ) *
        Real.sqrt ((Nat.floor (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ))) : ℝ) + 1)) ≤ δ := by
  let N : ℕ := Nat.floor (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)))
  -- The successor of the floor bounds the real iteration threshold from above.
  have hFloor : (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)) : ℝ) < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)))
  have hThreshold :
      ((1 : ℝ) / α ^ (2 : ℕ)) ^ (2 : ℕ) / δ ^ (2 : ℕ) =
        1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)) := by
    rw [div_pow, one_pow, ← pow_mul, div_div]
  have hCount : ((1 : ℝ) / α ^ (2 : ℕ)) ^ (2 : ℕ) / δ ^ (2 : ℕ) - 1 ≤ (N : ℝ) := by
    rw [hThreshold]
    exact sub_le_iff_le_add.mpr hFloor.le
  have hScale : (0 : ℝ) ≤ 1 / α ^ (2 : ℕ) :=
    div_nonneg zero_le_one (pow_nonneg hα.le 2)
  rw [← div_div]
  exact rate_bound_of_iteration_count_lb (1 / α ^ (2 : ℕ)) δ N hScale hδ hCount

/-- At any stage `N` of a scalar-radius scheme with an inverse-square-root gap estimate
relative to a nonnegative value `fStar`, a stage coefficient of at most `δ` gives an
iterate gap of at most `δ * fStar`. -/
private lemma gap_le_delta_mul_value_of_coefficient_le
    {X : Type u} (f : X → ℝ) (G : ℕ → ℝ → X) (rhoHat α δ fStar : ℝ) (N : ℕ)
    (hfStar_nonneg : 0 ≤ fStar)
    (hEstimate :
      ∀ k : ℕ,
        f (G k rhoHat) - fStar ≤
          (1 / (α ^ (2 : ℕ) * Real.sqrt (k + 1 : ℝ))) * fStar)
    (hCoeff : 1 / (α ^ (2 : ℕ) * Real.sqrt (N + 1 : ℝ)) ≤ δ) :
    f (G N rhoHat) - fStar ≤ δ * fStar := by
  have hScaled : (1 / (α ^ (2 : ℕ) * Real.sqrt (N + 1 : ℝ))) * fStar ≤ δ * fStar := by
    -- Scaling the scalar coefficient bound by the nonnegative optimal value keeps the inequality.
    exact mul_le_mul_of_nonneg_right hCoeff hfStar_nonneg
  -- Specializing the stagewise estimate at the chosen index closes the gap bound.
  exact (hEstimate N).trans hScaled

/-- Suppose `α` and `δ` are positive, `fStar` is nonnegative, and each iterate `G k rhoHat`
satisfies the subgradient approximation estimate
`f (G k rhoHat) - fStar ≤ (1 / (α² * √(k + 1))) * fStar`.
The iterate at the natural floor of `1 / (α⁴ * δ²)` then has objective value
at most `(1 + δ) * fStar`. -/
theorem value_le_one_add_mul_of_inverse_sqrt_gap
    {X : Type u} (f : X → ℝ) (G : ℕ → ℝ → X) (rhoHat α δ fStar : ℝ)
    (hα : 0 < α) (hδ : 0 < δ) (hfStar_nonneg : 0 ≤ fStar)
    (hEstimate :
      ∀ k : ℕ,
        f (G k rhoHat) - fStar ≤
          (1 / (α ^ (2 : ℕ) * Real.sqrt (k + 1 : ℝ))) * fStar) :
    f (G (Nat.floor (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)))) rhoHat) ≤ (1 + δ) * fStar := by
  let N : ℕ := Nat.floor (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)))
  have hCoeff :
      1 / (α ^ (2 : ℕ) * Real.sqrt (N + 1 : ℝ)) ≤ δ := by
    -- The floor choice of `N` gives exactly the coefficient bound needed at stage `N`.
    simpa [N] using chosen_coefficient_le_delta α δ hα hδ
  have hGap : f (G N rhoHat) - fStar ≤ δ * fStar := by
    -- The stagewise estimate at stage `N` converts directly into the desired gap bound.
    exact gap_le_delta_mul_value_of_coefficient_le
      f G rhoHat α δ fStar N hfStar_nonneg hEstimate hCoeff
  have hValue : f (G N rhoHat) ≤ δ * fStar + fStar := by
    -- Rearranging the gap bound isolates the iterate value on the left-hand side.
    exact (sub_le_iff_le_add.1 hGap)
  -- The final algebraic rewrite matches the relative bound `(1 + δ) f*` form.
  calc
    f (G N rhoHat) ≤ δ * fStar + fStar := hValue
    _ = (1 + δ) * fStar := by ring

section TerminationBounds

variable {X : Type u}

/-- The total number of lower-level gradient steps used by the relative-scale subgradient
approximation trajectory up to its stopping time, assuming that each stage uses
`blockLength δ α` lower-level steps. -/
def totalLowerLevelSteps
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) : ℕ :=
  stoppingTime hTerminate *
    blockLength δ α

/-- Expanding `totalLowerLevelSteps` gives the product of the
stopping time and the per-stage lower-level step count. -/
theorem totalLowerLevelSteps_def
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0) :
    totalLowerLevelSteps hTerminate =
      stoppingTime hTerminate *
        blockLength δ α :=
  rfl

variable [NormedAddCommGroup X]
variable {f : X → ℝ} {G : ℕ → ℝ → X} {x0 xStar : X} {δ α γ0 γ1 : ℝ}

variable (hTerminate : Terminates G f x0 δ α γ0)

/-- The stopping factor `1 / √e` is exactly `exp (-(1 : ℝ) / 2)`. -/
private lemma stoppingFactor_eq_exp_neg_half :
    stoppingFactor = Real.exp (-(1 : ℝ) / 2) := by
  -- Rewrite the square-root form through `exp (1 / 2)` and then invert the exponential.
  rw [stoppingFactor_def, ← Real.exp_half (1 : ℝ)]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- Through the first stopping index, each preceding failed stopping test gives one factor
of `exp (-1 / 2)`. At stage `t`, the objective is at most `exp (−t / 2) * f x0`. -/
theorem value_le_exp_decay_before_stop :
    ∀ ⦃t : ℕ⦄, t ≤ stoppingIndex hTerminate →
      f (iterate G f x0 δ α γ0 t) ≤ Real.exp (-(t : ℝ) / 2) * f x0 := by
  have _ := (inferInstance : NormedAddCommGroup X)
  intro t ht
  induction t with
  | zero =>
      -- The geometric envelope is exact at the initial iterate.
      simp
  | succ t ih =>
      -- Each preterminal stage fails the stopping test, so one more factor `exp (-1 / 2)` is
      -- gained before the accepted stage.
      have ht_lt : t < stoppingIndex hTerminate := Nat.lt_of_succ_le ht
      have hfail :
          f (iterate G f x0 δ α γ0 (t + 1)) <
            stoppingFactor * f (iterate G f x0 δ α γ0 t) :=
        stoppingIndex_min hTerminate ht_lt
      have hprev :
          f (iterate G f x0 δ α γ0 t) ≤ Real.exp (-(t : ℝ) / 2) * f x0 :=
        ih (Nat.le_of_lt ht_lt)
      have hfactor_nonneg : 0 ≤ stoppingFactor := by
        rw [stoppingFactor_eq_exp_neg_half]
        positivity
      have hstep :
          f (iterate G f x0 δ α γ0 (t + 1)) ≤
            stoppingFactor *
              (Real.exp (-(t : ℝ) / 2) * f x0) := by
        exact (le_of_lt hfail).trans (mul_le_mul_of_nonneg_left hprev hfactor_nonneg)
      calc
        f (iterate G f x0 δ α γ0 (t + 1))
            ≤ stoppingFactor *
                (Real.exp (-(t : ℝ) / 2) * f x0) := hstep
        _ = Real.exp (-((t + 1 : ℕ) : ℝ) / 2) * f x0 := by
              calc
                stoppingFactor *
                    (Real.exp (-(t : ℝ) / 2) * f x0)
                    = (Real.exp (-(1 : ℝ) / 2) * Real.exp (-(t : ℝ) / 2)) * f x0 := by
                        rw [stoppingFactor_eq_exp_neg_half]
                        ring
                _ = Real.exp ((-(1 : ℝ) / 2) + (-(t : ℝ) / 2)) * f x0 := by
                      rw [← Real.exp_add]
                _ = Real.exp (-((t + 1 : ℕ) : ℝ) / 2) * f x0 := by
                      congr 2
                      norm_num [Nat.cast_add]
                      ring_nf

/-- If the initial value is positive and the global minimum is at least `α * f x0`
for positive `α`, then the stopping index `s` satisfies `exp (s / 2) ≤ 1 / α`. -/
private lemma exp_half_index_le_one_div_alpha
    (hα : 0 < α)
    (hInitialValue_pos : 0 < f x0)
    (hxStar : IsMinOn f Set.univ xStar)
    (hOptimalValue_lower : α * f x0 ≤ f xStar) :
    Real.exp ((stoppingIndex hTerminate : ℝ) / 2) ≤ 1 / α := by
  have _ := (inferInstance : NormedAddCommGroup X)
  -- Compare the preterminal iterate both with the global optimum and with the decay envelope.
  have hs_lower : f xStar ≤ f (iterate G f x0 δ α γ0 (stoppingIndex hTerminate)) :=
    (isMinOn_univ_iff.mp hxStar) (iterate G f x0 δ α γ0 (stoppingIndex hTerminate))
  have hs_decay :
      f (iterate G f x0 δ α γ0 (stoppingIndex hTerminate)) ≤ Real.exp (-(stoppingIndex hTerminate : ℝ) / 2) * f x0 :=
    value_le_exp_decay_before_stop
      (hTerminate := hTerminate) le_rfl
  have hcomparison :
      α * f x0 ≤ Real.exp (-(stoppingIndex hTerminate : ℝ) / 2) * f x0 :=
    hOptimalValue_lower.trans (hs_lower.trans hs_decay)
  have halpha_le_exp_neg :
      α ≤ Real.exp (-(stoppingIndex hTerminate : ℝ) / 2) :=
    le_of_mul_le_mul_right hcomparison hInitialValue_pos
  -- Multiplying by `exp (s / 2)` cancels the decay factor and isolates the stopping index.
  have hexp_mul_le_one :
      Real.exp ((stoppingIndex hTerminate : ℝ) / 2) * α ≤ 1 := by
    have hmul :
        Real.exp ((stoppingIndex hTerminate : ℝ) / 2) * α ≤
          Real.exp ((stoppingIndex hTerminate : ℝ) / 2) * Real.exp (-(stoppingIndex hTerminate : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left halpha_le_exp_neg (Real.exp_nonneg _)
    calc
      Real.exp ((stoppingIndex hTerminate : ℝ) / 2) * α ≤
          Real.exp ((stoppingIndex hTerminate : ℝ) / 2) * Real.exp (-(stoppingIndex hTerminate : ℝ) / 2) := hmul
      _ = Real.exp (((stoppingIndex hTerminate : ℝ) / 2) + (-(stoppingIndex hTerminate : ℝ) / 2)) := by
            rw [← Real.exp_add]
      _ = Real.exp 0 := by
            congr 1
            ring
      _ = 1 := by simp
  exact (le_div_iff₀ hα).2 (by simpa [mul_comm] using hexp_mul_le_one)

/-- If `γ1 / γ0 ≤ √e / α` and the stopping inequality holds at block length `N`,
then the scalar coefficient `(γ1 / γ0) / √(N + 1)` is at most `δ / (1 + δ)`. -/
private lemma terminal_ratio_le_delta_div_one_add_delta
    (hParameter_bound : γ1 / γ0 ≤ Real.sqrt (Real.exp 1) / α)
    (hTermination_rule :
      Real.sqrt (Real.exp 1) /
          (α *
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) ≤
        δ / (1 + δ))
    : ((γ1 / γ0) /
          Real.sqrt
            ((blockLength δ α : ℝ) + 1)) ≤
        δ / (1 + δ) := by
  -- Scale the parameter bound by the terminal inverse square-root factor and invoke the stopping
  -- rule at the same block length.
  have hinv_nonneg :
      0 ≤
        (Real.sqrt
          ((blockLength δ α : ℝ) + 1))⁻¹ := by
    positivity
  have hscaled :
      ((γ1 / γ0) /
          Real.sqrt
            ((blockLength δ α : ℝ) + 1)) ≤
        (Real.sqrt (Real.exp 1) / α) /
          Real.sqrt
            ((blockLength δ α : ℝ) + 1) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hParameter_bound hinv_nonneg
  exact hscaled.trans (by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hTermination_rule)

/-- Scaling the a priori radius bound by the nonnegative coefficient
`γ1 / √(N + 1)` bounds the scaled distance by `((γ1 / γ0) / √(N + 1)) * f xStar`. -/
private lemma scaled_distance_le
    (hcoeff_nonneg :
      0 ≤
        γ1 /
          Real.sqrt
            ((blockLength δ α : ℝ) + 1))
    (hOptimal_solution_distance : ‖x0 - xStar‖ ≤ aPrioriRadiusEstimate f γ0 xStar) :
    (γ1 /
        Real.sqrt
          ((blockLength δ α : ℝ) + 1)) *
        ‖x0 - xStar‖ ≤
      (((γ1 / γ0) /
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) *
          f xStar) := by
  -- Scale the radius estimate by the nonnegative coefficient and then rewrite the scalar factor.
  have hdistance_scaled :
      (γ1 /
          Real.sqrt
            ((blockLength δ α : ℝ) + 1)) *
          ‖x0 - xStar‖ ≤
        (γ1 /
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) *
          aPrioriRadiusEstimate f γ0 xStar := by
    exact mul_le_mul_of_nonneg_left hOptimal_solution_distance hcoeff_nonneg
  simpa [aPrioriRadiusEstimate_eq_div, div_eq_mul_inv,
    mul_assoc, mul_left_comm, mul_comm] using hdistance_scaled

/-- The final-stage subgradient estimate, the radius bound, and the fixed-block
parameter inequalities give a terminal objective gap of at most `δ * f xStar`. -/
private lemma terminal_gap_le_delta_mul_optimal
    (hα : 0 < α)
    (hδ : 0 < δ)
    (hInitialValue_pos : 0 < f x0)
    (hOptimalValue_lower : α * f x0 ≤ f xStar)
    (hOptimal_solution_distance : ‖x0 - xStar‖ ≤ aPrioriRadiusEstimate f γ0 xStar)
    (hParameter_bound : γ1 / γ0 ≤ Real.sqrt (Real.exp 1) / α)
    (hFinalStage_gap :
      f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) - f xStar ≤
        (γ1 /
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) *
          ‖x0 - xStar‖)
    (hTermination_rule :
      Real.sqrt (Real.exp 1) /
          (α *
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) ≤
        δ / (1 + δ))
    : f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) - f xStar ≤ δ * f xStar := by
  let coeff : ℝ :=
    γ1 /
      Real.sqrt
        ((blockLength δ α : ℝ) + 1)
  have hfStar_pos : 0 < f xStar := by
    have hscaled_pos : 0 < α * f x0 := mul_pos hα hInitialValue_pos
    exact lt_of_lt_of_le hscaled_pos hOptimalValue_lower
  have hfStar_nonneg : 0 ≤ f xStar := hfStar_pos.le
  have hratio_bound :
      ((γ1 / γ0) /
          Real.sqrt
            ((blockLength δ α : ℝ) + 1)) ≤
        δ / (1 + δ) :=
    terminal_ratio_le_delta_div_one_add_delta
      (δ := δ) (α := α) hParameter_bound hTermination_rule
  have hratio_scaled :
      (((γ1 / γ0) /
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) *
          f xStar) ≤
        (δ / (1 + δ)) * f xStar := by
    exact mul_le_mul_of_nonneg_right hratio_bound hfStar_nonneg
  have hratio_le_delta : δ / (1 + δ) ≤ δ := by
    have hOne_add_δ : 0 < 1 + δ := by linarith
    refine (div_le_iff₀ hOne_add_δ).2 ?_
    nlinarith [hδ]
  have hdelta_scaled :
      (δ / (1 + δ)) * f xStar ≤ δ * f xStar := by
    exact mul_le_mul_of_nonneg_right hratio_le_delta hfStar_nonneg
  by_cases hcoeff_nonneg : 0 ≤ coeff
  · -- With a nonnegative coefficient, scale the radius bound and then compress the scalar factor.
    have hdistance_scaled :
        coeff * ‖x0 - xStar‖ ≤
          (((γ1 / γ0) /
                Real.sqrt
                  ((blockLength δ α : ℝ) + 1)) *
              f xStar) := by
      simpa [coeff] using
        scaled_distance_le
          (δ := δ) (α := α) (f := f) (γ0 := γ0) (γ1 := γ1) (x0 := x0) (xStar := xStar)
          hcoeff_nonneg hOptimal_solution_distance
    exact hFinalStage_gap.trans (hdistance_scaled.trans (hratio_scaled.trans hdelta_scaled))
  · -- If the terminal coefficient is nonpositive, the final-stage gap is already nonpositive.
    have hcoeff_le_zero : coeff ≤ 0 := le_of_not_ge hcoeff_nonneg
    have hcoeff_mul_nonpos : coeff * ‖x0 - xStar‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_le_zero (norm_nonneg _)
    have hgap_nonpos : f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) - f xStar ≤ 0 := hFinalStage_gap.trans hcoeff_mul_nonpos
    have hdelta_nonneg : 0 ≤ δ * f xStar := by positivity
    exact hgap_nonpos.trans hdelta_nonneg

/-- For positive `α` and `δ`, the block length is bounded above by the
unfloored expression `(e / α²) (1 + 1 / δ)²`. -/
private lemma blockLength_le_unfloored
    (hα : 0 < α)
    (hδ : 0 < δ) :
    (blockLength δ α : ℝ) ≤
      ((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ) := by
  have hexpr_nonneg :
      0 ≤ ((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ) := by
    positivity
  -- `Nat.floor` is always bounded above by the real expression it floors.
  simpa [blockLength_def] using Nat.floor_le hexpr_nonneg

/-- For `0 < α ≤ 1` and positive initial value `f x0`, if the global minimum
`f xStar` is at least `α * f x0`, the stopping time is at most `1 + 2 log (1 / α)`. -/
theorem stoppingTime_le
    (hα : 0 < α)
    (hα_le_one : α ≤ 1)
    (hInitialValue_pos : 0 < f x0)
    (hxStar : IsMinOn f Set.univ xStar)
    (hOptimalValue_lower : α * f x0 ≤ f xStar)
    : (stoppingTime hTerminate : ℝ) ≤ 1 + 2 * Real.log (1 / α) := by
  have _ := hα_le_one
  -- The preterminal decay helper isolates the logarithmic scalar bound on the stopping index.
  have hs_le_log :
      (stoppingIndex hTerminate : ℝ) / 2 ≤ Real.log (1 / α) :=
    (Real.le_log_iff_exp_le (one_div_pos.mpr hα)).2
      (exp_half_index_le_one_div_alpha
        (hTerminate := hTerminate) hα hInitialValue_pos hxStar hOptimalValue_lower)
  -- Rewriting `T = s + 1` finishes the source stopping-time estimate.
  calc
    (stoppingTime hTerminate : ℝ) = (stoppingIndex hTerminate : ℝ) + 1 := by
      simp [stoppingTime]
    _ ≤ 1 + 2 * Real.log (1 / α) := by
      linarith [hs_le_log]

/-- For positive tolerance `δ`, the terminal objective is at most `(1 + δ) * f xStar`
under the initial normalization, the a priori distance and coefficient bounds, the supplied
final-stage subgradient estimate, and the stopping inequality at the fixed block length. -/
theorem terminal_value_le
    (hα : 0 < α)
    (hα_le_one : α ≤ 1)
    (hδ : 0 < δ)
    (hInitialValue_pos : 0 < f x0)
    (hxStar : IsMinOn f Set.univ xStar)
    (hOptimalValue_lower : α * f x0 ≤ f xStar)
    (hOptimal_solution_distance : ‖x0 - xStar‖ ≤ aPrioriRadiusEstimate f γ0 xStar)
    (hParameter_bound : γ1 / γ0 ≤ Real.sqrt (Real.exp 1) / α)
    (hFinalStage_gap :
      f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) - f xStar ≤
        (γ1 /
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) *
          ‖x0 - xStar‖)
    (hTermination_rule :
      Real.sqrt (Real.exp 1) /
          (α *
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) ≤
        δ / (1 + δ))
    : f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) ≤ (1 + δ) * f xStar := by
  have _ := hα_le_one
  have _ := hxStar
  -- First compress the final-stage estimate to a direct `δ * f(xStar)` gap bound.
  have hgap :
      f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) - f xStar ≤ δ * f xStar :=
    terminal_gap_le_delta_mul_optimal
      (hTerminate := hTerminate) hα hδ hInitialValue_pos hOptimalValue_lower
      hOptimal_solution_distance hParameter_bound hFinalStage_gap hTermination_rule
  have hvalue : f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) ≤ δ * f xStar + f xStar :=
    sub_le_iff_le_add.mp hgap
  -- Rearranging the gap bound matches the source `(1 + δ) f(xStar)` conclusion.
  calc
    f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) ≤ δ * f xStar + f xStar := hvalue
    _ = (1 + δ) * f xStar := by ring

/-- For `0 < α ≤ 1` and positive `δ` and `f x0`, if the global minimum is at least
`α * f x0`, the total number of lower-level gradient steps is at most
`(e / α²) (1 + 1 / δ)² (1 + 2 log (1 / α))`. -/
theorem totalLowerLevelSteps_le
    (hα : 0 < α)
    (hα_le_one : α ≤ 1)
    (hδ : 0 < δ)
    (hInitialValue_pos : 0 < f x0)
    (hxStar : IsMinOn f Set.univ xStar)
    (hOptimalValue_lower : α * f x0 ≤ f xStar)
    :
    (totalLowerLevelSteps hTerminate : ℝ) ≤
      ((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ) *
        (1 + 2 * Real.log (1 / α)) := by
  have htime :
      (stoppingTime hTerminate : ℝ) ≤ 1 + 2 * Real.log (1 / α) :=
    stoppingTime_le
      (hTerminate := hTerminate) hα hα_le_one hInitialValue_pos hxStar hOptimalValue_lower
  have hblock :
      (blockLength δ α : ℝ) ≤
        ((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ) :=
    blockLength_le_unfloored hα hδ
  have htime_nonneg : 0 ≤ 1 + 2 * Real.log (1 / α) := by
    have hT_nonneg : 0 ≤ (stoppingTime hTerminate : ℝ) := by positivity
    linarith [htime, hT_nonneg]
  -- Bound the stopping-time and block-length factors separately, then combine them through the
  -- product formula for the total lower-level work.
  rw [totalLowerLevelSteps_def, Nat.cast_mul]
  have htime_mul :
      (stoppingTime hTerminate : ℝ) * (blockLength δ α : ℝ) ≤
        (1 + 2 * Real.log (1 / α)) *
          (blockLength δ α : ℝ) := by
    exact mul_le_mul_of_nonneg_right htime (by positivity)
  have hblock_mul :
      (1 + 2 * Real.log (1 / α)) *
          (blockLength δ α : ℝ) ≤
        (1 + 2 * Real.log (1 / α)) *
          (((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hblock htime_nonneg
  calc
    (stoppingTime hTerminate : ℝ) * (blockLength δ α : ℝ) ≤
        (1 + 2 * Real.log (1 / α)) *
          (blockLength δ α : ℝ) := htime_mul
    _ ≤ (1 + 2 * Real.log (1 / α)) *
          (((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ)) := hblock_mul
    _ = ((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ) *
          (1 + 2 * Real.log (1 / α)) := by
            ring

end TerminationBounds

end ReasLib.Optimization.RelativeScaleSubgradient

end
end
