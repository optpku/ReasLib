module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.Extr

public import ReasLib.Optimization.Algorithms.Stepsize.FixedIteration

open scoped BigOperators

section

variable {ι : Type*} [Fintype ι]

/- Lemma 9.15. The uniform step family is the constant function with value
`√(α / (β * card ι))`. -/
#check (fixed_iteration_uniform_steps_eq_const (ι := ι) :
  ∀ α β : ℝ,
    fixed_iteration_uniform_steps ι α β = fun _ ↦ Real.sqrt (α / (β * Fintype.card ι)))

#check (fixed_iteration_objective (ι := ι) : ℝ → ℝ → (ι → ℝ) → ℝ)

#check (fixed_iteration_uniform_steps ι : ℝ → ℝ → ι → ℝ)

#check (fixed_iteration_uniform_steps_apply (ι := ι) :
  ∀ (α β : ℝ) (i : ι),
    fixed_iteration_uniform_steps ι α β i = Real.sqrt (α / (β * Fintype.card ι)))

variable [Nonempty ι]

#check (fixed_iteration_uniform_steps_pos (ι := ι) :
  ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ i : ι, 0 < fixed_iteration_uniform_steps ι α β i)

#check (fixedIterationObjectiveGeReducedObjective (ι := ι) :
  ∀ {α β : ℝ}, 0 < β → ∀ {t : ι → ℝ}, (∀ i, 0 < t i) →
    let S := ∑ i, t i
    let n : ℝ := Fintype.card ι
    fixed_iteration_objective α β t ≥ α / S + (β / n) * S)

#check (fixed_iteration_objective_minimized_by_uniform_steps (ι := ι) :
  ∀ {α β : ℝ}, 0 < α → 0 < β →
    IsMinOn (fixed_iteration_objective α β)
      {t : ι → ℝ | ∀ i, 0 < t i}
      (fixed_iteration_uniform_steps ι α β))

#check (fixed_iteration_objective_uniform_step_value (ι := ι) :
  ∀ {α β : ℝ}, 0 < α → 0 < β →
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β) =
      2 * Real.sqrt (α * β / Fintype.card ι))

end
