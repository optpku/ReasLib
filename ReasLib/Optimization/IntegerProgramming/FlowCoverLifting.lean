module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

open scoped BigOperators

/-- The attainable objective values for an ordered flow-cover with coefficients `a`,
excess `lam` and residual capacity `b - z`. A Boolean selection bounds each
nonnegative flow by its selected coefficient. Each objective value sums the flows
and adds the positive part of `a i - lam` at each unselected coordinate. -/
def flow_cover_lifting_objective_values
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z : ℝ) : Set ℝ :=
  {v | ∃ x : Fin t → Bool, ∃ y : Fin t → ℝ,
      (∀ i, 0 ≤ y i) ∧
        (∑ i, y i) ≤ b - z ∧
        (∀ i, y i ≤ a i * (if x i then (1 : ℝ) else 0)) ∧
          v =
            ∑ i, (y i + max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0))}

/-- A real value belongs to the attainable set exactly when a Boolean selection
and a nonnegative flow satisfy the residual capacity and coordinate bounds
and the value equals the sum of the flows and the excess at unselected coordinates. -/
@[simp] theorem mem_flow_cover_lifting_objective_values_iff
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z v : ℝ) :
    v ∈ flow_cover_lifting_objective_values b lam a z ↔
      ∃ x : Fin t → Bool, ∃ y : Fin t → ℝ,
        (∀ i, 0 ≤ y i) ∧
          (∑ i, y i) ≤ b - z ∧
          (∀ i, y i ≤ a i * (if x i then (1 : ℝ) else 0)) ∧
            v =
              ∑ i, (y i + max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0)) := Iff.rfl

/-- The ordered flow-cover lifting function is `b` minus the real supremum of the
attainable objective values at residual capacity `b - z`. -/
noncomputable def flow_cover_lifting_function
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z : ℝ) : ℝ :=
  b - sSup (flow_cover_lifting_objective_values b lam a z)

end
