/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Profile
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

/-!
# Exact line-search runs

`LineSearch.Run` records an iteration on a complete real inner product space.
At each iterate it chooses a direction with negative gradient pairing, minimizes
the objective along the nonnegative ray, and updates the iterate by that step.
The stopping test compares the norm of the next gradient with the run's tolerance.
-/

public section

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An unconstrained exact line-search run for a real-valued objective on a complete real
inner product space. Starting at `x0` with tolerance `ε ≥ 0`, each step records a gradient
`g k` at `x k` and a descent direction `d k`. The objective at step size `α k` is at most
its value at every nonnegative trial step, and the next iterate is
`x (k + 1) = x k + α k • d k`. -/
structure Run (f : E → ℝ) where
  ε : ℝ
  x0 : E
  x : ℕ → E
  g : ℕ → E
  d : ℕ → E
  α : ℕ → ℝ
  epsilon_nonneg : 0 ≤ ε
  x_zero : x 0 = x0
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  descentDirection : ∀ k : ℕ, inner ℝ (g k) (d k) < 0
  exactLineSearch : ∀ k : ℕ, IsMinOn (profile f (x k) (d k)) (Set.Ici 0) (α k)
  update : ∀ k : ℕ, x (k + 1) = x k + α k • d k

namespace Run

variable {f : E → ℝ}

/-- The recorded gradient at each iterate equals the canonical gradient of the objective. -/
theorem gradient_eq (A : Run f) (k : ℕ) :
    gradient f (A.x k) = A.g k :=
  (A.hasGradientAt k).gradient

/-- The stopping test after step `k` holds when the gradient norm at the next iterate is at
most the run's tolerance. -/
@[expose]
def stopsAfter (A : Run f) (k : ℕ) : Prop :=
  ‖A.g (k + 1)‖ ≤ A.ε

/-- The stopping test after step `k` is equivalent to the canonical gradient at the next
iterate having norm at most the run's tolerance. -/
theorem stopsAfter_iff (A : Run f) (k : ℕ) :
    A.stopsAfter k ↔ ‖gradient f (A.x (k + 1))‖ ≤ A.ε := by
  simp [stopsAfter, A.gradient_eq (k + 1)]

/-- Each step uses a descent direction, attains a profile value at most that of every
nonnegative trial step, and updates the iterate by the selected scaled direction. -/
theorem step_spec (A : Run f) (k : ℕ) :
    inner ℝ (A.g k) (A.d k) < 0 ∧
      IsMinOn (profile f (A.x k) (A.d k)) (Set.Ici 0) (A.α k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k :=
  ⟨A.descentDirection k, A.exactLineSearch k, A.update k⟩

end Run

end LineSearch
