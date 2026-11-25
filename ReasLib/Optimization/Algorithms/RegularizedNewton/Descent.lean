module

public import ReasLib.Optimization.Algorithms.RegularizedNewton.Trajectory
public import ReasLib.Optimization.Algorithms.RegularizedNewton.Acceptance
public import Mathlib.Order.Monotone.Basic

public section

universe u

namespace RelaxedRegularizedNewtonIteration

open RegularizedNewton

variable {X : Type u}

/-- Along a relaxed regularized Newton trajectory with update `x_{k+1} = T_{M_k}(x_k)`,
suppose every step satisfies `f (T_{M_k}(x_k)) ≤ \tilde f_{M_k}(x_k)` and every visited model
value `\tilde f_{M_k}(x_k)` underestimates `f(x_k)`. Then `f(x_{k+1}) ≤ f(x_k)` for every
natural index `k`. -/
theorem objectiveSuccLeOfAccepting
    {f : X → ℝ}
    {stepMap : ℝ → X → X}
    {modelValue : ℝ → X → ℝ}
    {L : ℝ}
    (method : RelaxedRegularizedNewtonIteration stepMap L)
    (haccept :
      ∀ k : ℕ,
        method.regularization k ∈ acceptingParameters f stepMap modelValue (method.x k))
    (modelValue_le_objective :
      ∀ k : ℕ, modelValue (method.regularization k) (method.x k) ≤ f (method.x k))
    (k : ℕ) :
    f (method.x (k + 1)) ≤ f (method.x k) := by
  rw [method.x_succ k]
  exact le_trans
    ((mem_acceptingParameters_iff
      f stepMap modelValue (method.x k) (method.regularization k)).1 (haccept k))
    (modelValue_le_objective k)

/-- If every step of a relaxed regularized Newton trajectory passes the acceptance test and every
visited model value underestimates the objective at the current iterate, then the objective
values form an antitone sequence. -/
theorem objectiveAntitoneOfAccepting
    {f : X → ℝ}
    {stepMap : ℝ → X → X}
    {modelValue : ℝ → X → ℝ}
    {L : ℝ}
    (method : RelaxedRegularizedNewtonIteration stepMap L)
    (haccept :
      ∀ k : ℕ,
        method.regularization k ∈ acceptingParameters f stepMap modelValue (method.x k))
    (modelValue_le_objective :
      ∀ k : ℕ, modelValue (method.regularization k) (method.x k) ≤ f (method.x k)) :
    Antitone (fun k ↦ f (method.x k)) :=
  antitone_nat_of_succ_le (objectiveSuccLeOfAccepting method haccept modelValue_le_objective)

end RelaxedRegularizedNewtonIteration
