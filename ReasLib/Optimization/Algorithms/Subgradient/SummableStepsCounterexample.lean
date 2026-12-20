/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.Iteration
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable step sizes can converge to a nonminimizer

For the absolute-value objective on the real line, start at `1` and take
subgradient steps of size `2⁻⁽ᵗ⁺²⁾`. The iterates stay positive, so the
constant direction `1` is a valid subgradient at every step. The step sizes
sum to `1 / 2`, and the iterates converge to `1 / 2` while the objective
attains its minimum at zero.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 8.
-/

@[expose] public section

namespace ReasLib.Optimization.Subgradient.SummableStepsCounterexample

open scoped BigOperators
open ReasLib.Analysis.Convex (is_subgradient_on)

/-- The convex objective that takes the absolute value of the sole coordinate. -/
def objective
    (x : Fin 1 → ℝ) : ℝ :=
  |x 0|

/-- The summable nonnegative stepsizes `α_t = 2^{-(t+2)}`. -/
noncomputable def steps
    (t : ℕ) : ℝ :=
  ((2 : ℝ) ^ (t + 2))⁻¹

/-- The starting point `x₀ = 1`. -/
def start : Fin 1 → ℝ :=
  fun _ ↦ 1

/-- The chosen subgradient is constantly equal to `1`, which is valid because all iterates stay
positive. -/
def directions :
    ℕ → Fin 1 → ℝ :=
  fun _ _ ↦ 1

/-- The iterates are the successive partial-sum updates
`x_t = 1 - ∑ s < t, α_s`. -/
noncomputable def iterates :
    ℕ → Fin 1 → ℝ :=
  fun t _ ↦ 1 - (Finset.range t).sum steps

/-- The limit is the nonoptimal point `1/2`. -/
noncomputable def limit : Fin 1 → ℝ :=
  fun _ ↦ (1 / 2 : ℝ)

/-- After subtracting the first `t` geometric steps from `1`, the iterate is
`1 / 2 + 2^(-(t+1))`. -/
lemma iterates_eq_half_add_tail
    (t : ℕ) :
    iterates t =
      fun _ ↦ (1 / 2 : ℝ) + ((2 : ℝ) ^ (t + 1))⁻¹ := by
  induction t with
  | zero =>
      -- The initial iterate is `1 = 1/2 + 1/2`.
      ext i
      fin_cases i
      norm_num [iterates]
  | succ t ih =>
      ext i
      fin_cases i
      have ih0 :
          iterates t 0 =
            (1 / 2 : ℝ) + ((2 : ℝ) ^ (t + 1))⁻¹ := by
        simpa using congrArg (fun f : Fin 1 → ℝ ↦ f 0) ih
      have hdouble :
          ((2 : ℝ) ^ (t + 1))⁻¹ = 2 * ((2 : ℝ) ^ (t + 2))⁻¹ := by
        -- The next geometric tail is exactly half the previous one.
        have hpow :
            (2 : ℝ) ^ (t + 2) = (2 : ℝ) ^ (t + 1) * 2 := by
          rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]
        rw [hpow]
        field_simp
      -- Expand one more partial sum and simplify the remaining geometric term.
      calc
        iterates (t + 1) 0
            = iterates t 0 -
                steps t := by
              simp [iterates, Finset.sum_range_succ]
              ring
        _ = ((1 / 2 : ℝ) + ((2 : ℝ) ^ (t + 1))⁻¹) -
              steps t := by
              rw [ih0]
        _ = (1 / 2 : ℝ) + ((2 : ℝ) ^ (t + 2))⁻¹ := by
              rw [steps, hdouble]
              ring

/-- The constant vector `1` is a subgradient of `x ↦ |x|` at every iterate,
since the iterates stay positive. -/
private lemma subgradientAt_iterates
    (t : ℕ) :
    is_subgradient_on
      objective Set.univ
      (iterates t)
      (directions t) := by
  refine ReasLib.Analysis.Convex.is_subgradient_on_univ_of_ineq ?_
  intro y
  have hiter :
      iterates t 0 =
        (1 / 2 : ℝ) + ((2 : ℝ) ^ (t + 1))⁻¹ := by
    simpa using congrArg (fun f : Fin 1 → ℝ ↦ f 0)
      (iterates_eq_half_add_tail t)
  have hiter_nonneg : 0 ≤ iterates t 0 := by
    have htail_nonneg : 0 ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := by positivity
    linarith
  have hfx :
      objective (iterates t) =
        iterates t 0 := by
    -- Positivity removes the absolute value at the current iterate.
    simp [objective, abs_of_nonneg hiter_nonneg]
  have hsum :
      ∑ i, directions t i *
        (y i - iterates t i) =
          y 0 - iterates t 0 := by
    -- In dimension one the affine term has only one coordinate.
    simp [directions]
  -- The affine lower bound reduces to the scalar inequality `|y₀| ≥ y₀`.
  calc
    objective y = |y 0| := rfl
    _ ≥ y 0 := by exact le_abs_self (y 0)
    _ =
        objective (iterates t) +
          ∑ i, directions t i *
            (y i - iterates t i) := by
          rw [hfx, hsum]
          ring

/-- The absolute-value function `x ↦ |x|` is convex. -/
theorem convexOn_objective :
    ConvexOn ℝ Set.univ objective := by
  -- Realize `x ↦ |x 0|` as the norm composed with the coordinate projection.
  simpa [objective, Function.comp_def, Real.norm_eq_abs] using!
    (convexOn_univ_norm.comp_linearMap (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ))

/-- The geometric stepsizes `α_t = 2^{-(t+2)}` are nonnegative. -/
theorem steps_nonneg
    (t : ℕ) :
    0 ≤ steps t := by
  -- Reciprocal powers of the positive number `2` are nonnegative.
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (t + 2) := by positivity
  change 0 ≤ ((2 : ℝ) ^ (t + 2))⁻¹
  exact inv_nonneg.mpr hpow_nonneg

/-- The geometric stepsizes `α_t = 2^{-(t+2)}` are summable. -/
theorem summable_steps :
    Summable steps := by
  -- This is a geometric series with ratio `1/2`, scaled by `1/4`.
  have hgeom : Summable (fun t : ℕ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ t)) := by
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (1 / 4 : ℝ)
  have hsteps :
      steps = fun t : ℕ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ t) := by
    funext t
    rw [steps]
    rw [show ((1 / 2 : ℝ) ^ t) = ((2 : ℝ) ^ t)⁻¹ by simp [one_div, inv_pow]]
    rw [show t + 2 = t + 1 + 1 by omega, pow_succ, pow_succ]
    field_simp
    ring
  rw [hsteps]
  exact hgeom

/-- The iterates start at `x₀ = 1`. -/
theorem iterates_zero :
    iterates 0 = start := by
  -- The empty partial sum leaves the starting point unchanged.
  ext i
  fin_cases i
  simp [iterates, start]

/-- The iterates are generated by the subgradient method for
`x ↦ |x|` with the chosen stepsizes and subgradients. -/
theorem isMethodSequence :
    IsMethodSequence
      objective
      steps
      iterates
      directions := by
  intro t
  constructor
  · -- The chosen constant direction is a valid subgradient at every iterate.
    exact subgradientAt_iterates t
  · -- Expanding the next partial sum matches one subgradient step.
    ext i
    fin_cases i
    simp only [iterates, step_apply, directions, mul_one, Finset.sum_range_succ]
    ring

/-- The iterates converge to the limit point `1/2`. -/
theorem tendsto_iterates :
    Filter.Tendsto
      iterates
      Filter.atTop
      (nhds limit) := by
  refine tendsto_pi_nhds.2 ?_
  intro i
  fin_cases i
  have hpow :
      Filter.Tendsto
        (fun t : ℕ ↦ ((1 / 2 : ℝ) ^ t))
        Filter.atTop
        (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have htail :
      Filter.Tendsto
        (fun t : ℕ ↦ ((1 / 2 : ℝ) ^ (t + 1)))
        Filter.atTop
        (nhds 0) :=
    hpow.comp (Filter.tendsto_add_atTop_nat 1)
  have hcoord :
      Filter.Tendsto
        (fun t : ℕ ↦ (1 / 2 : ℝ) + ((1 / 2 : ℝ) ^ (t + 1)))
        Filter.atTop
        (nhds ((1 / 2 : ℝ) + 0)) :=
    tendsto_const_nhds.add htail
  -- Rewrite the iterate and the limit into the same scalar closed form.
  simpa [limit, iterates_eq_half_add_tail,
    one_div, inv_pow] using hcoord

/-- The limit `1/2` is not an optimal point of `x ↦ |x|`. -/
theorem not_isMinOn_limit :
    ¬ IsMinOn
      objective
      Set.univ
      limit := by
  intro hmin
  have hzero := isMinOn_iff.mp hmin (fun _ ↦ 0) (by simp)
  -- The origin has smaller objective value than the claimed limit `1/2`.
  simp [objective, limit] at hzero
  norm_num at hzero

end ReasLib.Optimization.Subgradient.SummableStepsCounterexample
