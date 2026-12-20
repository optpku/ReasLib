/-
Project repository: https://github.com/optpku/ReasLib
-/


/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.Extr

/-!
# Optimal stepsizes for a fixed iteration count

Over a nonempty finite index set of size `n`, the ratio of `α + β * ∑ i, (t i)^2`
to `∑ i, t i` is minimized over positive steps by the constant choice
`√(α / (β * n))` when both coefficients are positive. The minimum is
`2 * √(α * β / n)`. The proof first bounds the sum of squares in terms of the
total step length, then minimizes the resulting scalar bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι]

/-- The objective function in the fixed-iteration step-size optimization problem. -/
def fixed_iteration_objective (α β : ℝ) (t : ι → ℝ) : ℝ :=
  (α + β * ∑ k, (t k) ^ 2) / ∑ k, t k

/-- The constant real family with value `√(α / (β * card ι))`. -/
def fixed_iteration_uniform_steps (ι : Type*) [Fintype ι] (α β : ℝ) : ι → ℝ :=
  fun _ ↦ Real.sqrt (α / (β * Fintype.card ι))

/-- The uniform step family equals the constant function with value `√(α / (β * card ι))`. -/
theorem fixed_iteration_uniform_steps_eq_const (α β : ℝ) :
    fixed_iteration_uniform_steps ι α β = fun _ ↦ Real.sqrt (α / (β * Fintype.card ι)) := rfl

/-- Every coordinate of the uniform step family equals `√(α / (β * card ι))`. -/
@[simp] theorem fixed_iteration_uniform_steps_apply
    (α β : ℝ) (i : ι) :
    fixed_iteration_uniform_steps ι α β i = Real.sqrt (α / (β * Fintype.card ι)) := rfl

/-- The uniform step family is coordinatewise positive for positive coefficients
and a nonempty finite index type. -/
theorem fixed_iteration_uniform_steps_pos
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ i : ι, 0 < fixed_iteration_uniform_steps ι α β i := by
  -- The square-root argument is positive because `α`, `β`, and `|ι|` are positive.
  have hn : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have harg : 0 < α / (β * (Fintype.card ι : ℝ)) := by
    exact div_pos hα (mul_pos hβ hn)
  intro i
  -- Each coordinate is the positive square root of that positive scalar.
  simpa [fixed_iteration_uniform_steps_apply] using Real.sqrt_pos_of_pos harg

/-- The ratio objective of a positive finite family is bounded below by
`α / S + (β / card ι) * S`, where `S` is its total sum. -/
lemma fixedIterationObjectiveGeReducedObjective
    [Nonempty ι] {α β : ℝ} (hβ : 0 < β) {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    let S := ∑ i, t i
    let n : ℝ := Fintype.card ι
    fixed_iteration_objective α β t ≥ α / S + (β / n) * S := by
  classical
  let S := ∑ i, t i
  let Q := ∑ i, (t i) ^ 2
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hS : 0 < S := by
    simpa [S] using (Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty)
  -- Cauchy-Schwarz gives `S^2 ≤ n * Q` for the constant-one comparison family.
  have hsq : S ^ 2 ≤ n * Q := by
    simpa [S, Q, n, pow_two, mul_comm, mul_left_comm, mul_assoc] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t fun _ ↦ (1 : ℝ))
  -- Dividing the Cauchy bound by the positive denominators yields the reduced model.
  have hdiv : (β / n) * S ≤ β * Q / S := by
    have hqs : S / n ≤ Q / S := by
      field_simp [hS.ne', hn.ne']
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hsq
    have hβnonneg : 0 ≤ β := le_of_lt hβ
    have hmul := mul_le_mul_of_nonneg_left hqs hβnonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
  -- Rewrite the objective and insert the lower bound above.
  calc
    fixed_iteration_objective α β t
        = (α + β * Q) / S := by
            simp [fixed_iteration_objective, S, Q]
    _ = α / S + β * Q / S := by
          field_simp [hS.ne']
    _ ≥ α / S + (β / n) * S := by
          have hcomp : α / S + (β / n) * S ≤ α / S + β * Q / S := by
            simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hdiv (α / S)
          exact hcomp

/-- For positive coefficients and argument, the scalar expression
`α / s + (β / card ι) * s` is at least `2 * √(α * β / card ι)`. -/
private lemma fixedIterationReducedObjectiveGeOptimalValue
    [Nonempty ι] {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    let n : ℝ := Fintype.card ι
    α / s + (β / n) * s ≥ 2 * Real.sqrt (α * β / n) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have ha : 0 ≤ α / s := by
    exact le_of_lt (div_pos hα hs)
  have hb : 0 ≤ (β / n) * s := by
    exact le_of_lt (mul_pos (div_pos hβ hn) hs)
  have harg_nonneg : 0 ≤ α * β / n := by
    exact le_of_lt (div_pos (mul_pos hα hβ) hn)
  -- The square-root term is an exact square root of the product of the two summands.
  have hsq :
      (Real.sqrt (α * β / n)) ^ 2 = (α / s) * ((β / n) * s) := by
    rw [Real.sq_sqrt harg_nonneg]
    field_simp [hs.ne', hn.ne']
  -- Apply the squared AM-GM inequality with that exact witness.
  simpa [n, add_comm, add_left_comm, add_assoc] using
    two_mul_le_add_of_sq_le_mul ha hb hsq.le

/-- The ratio objective at the uniform step family equals `2 * √(α * β / card ι)`
for positive coefficients and a nonempty finite index type. -/
theorem fixed_iteration_objective_uniform_step_value
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β) =
      2 * Real.sqrt (α * β / Fintype.card ι) := by
  let n : ℝ := Fintype.card ι
  let c := Real.sqrt (α / (β * n))
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hc : 0 < c := by
    apply Real.sqrt_pos_of_pos
    exact div_pos hα (mul_pos hβ hn)
  have hc_sq : c ^ 2 = α / (β * n) := by
    simpa [c] using (Real.sq_sqrt (le_of_lt (div_pos hα (mul_pos hβ hn))))
  have hαeq : α = β * n * c ^ 2 := by
    rw [hc_sq]
    field_simp [hβ.ne', hn.ne']
  have hβc_sq : (β * c) ^ 2 = α * β / n := by
    calc
      (β * c) ^ 2 = β ^ 2 * c ^ 2 := by ring
      _ = β ^ 2 * (α / (β * n)) := by rw [hc_sq]
      _ = α * β / n := by
            field_simp [hβ.ne', hn.ne']
  have hβc : β * c = Real.sqrt (α * β / n) := by
    -- Identify `β * c` with the nonnegative square root of `α * β / n`.
    calc
      β * c = Real.sqrt ((β * c) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hβ) hc.le)]
      _ = Real.sqrt (α * β / n) := by rw [hβc_sq]
  -- Normalize the finite sums of the constant family and simplify with `c^2 = α / (β n)`.
  calc
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β)
        = (α + β * (n * c ^ 2)) / (n * c) := by
            unfold fixed_iteration_objective
            simp [c, n, pow_two]
    _ = (2 * β * n * c ^ 2) / (n * c) := by rw [hαeq]; ring
    _ = 2 * (β * c) := by
          field_simp [hn.ne', hc.ne']
    _ = 2 * Real.sqrt (α * β / n) := by rw [hβc]
    _ = 2 * Real.sqrt (α * β / Fintype.card ι) := by
          simp [n]

/-- For positive coefficients and a nonempty finite index type, the ratio objective
is minimized over coordinatewise positive families by the uniform step family. -/
theorem fixed_iteration_objective_minimized_by_uniform_steps
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMinOn (fixed_iteration_objective α β)
      {t : ι → ℝ | ∀ i, 0 < t i}
      (fixed_iteration_uniform_steps ι α β) := by
  refine isMinOn_iff.mpr ?_
  intro t ht
  -- First compare any feasible family with the reduced scalar model in `∑ i, t i`.
  have hlower :=
    fixedIterationObjectiveGeReducedObjective (ι := ι) (α := α) (β := β) hβ ht
  have hsum_pos : 0 < ∑ i, t i := (Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty)
  -- Then close the scalar model by AM-GM and identify the uniform family as the equality case.
  calc
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β)
        = 2 * Real.sqrt (α * β / Fintype.card ι) := by
            exact fixed_iteration_objective_uniform_step_value (ι := ι) hα hβ
    _ ≤ α / (∑ i, t i) + (β / (Fintype.card ι : ℝ)) * (∑ i, t i) := by
          simpa using
            fixedIterationReducedObjectiveGeOptimalValue (ι := ι) (α := α) (β := β)
              (s := ∑ i, t i) hα hβ hsum_pos
    _ ≤ fixed_iteration_objective α β t := by
          simpa using hlower

end
