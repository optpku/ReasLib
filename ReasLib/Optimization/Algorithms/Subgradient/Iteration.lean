/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.Subgradient
import Mathlib.Tactic.Abel

/-!
# Subgradient iterations

The recursive iteration subtracts the stepsize times the selected direction
at the current point. Admissibility requires the direction to satisfy the
subgradient inequality and the stepsize to be positive.

For sequences of real coordinate vectors, the module also gives a
stagewise subgradient trajectory predicate and expresses any iterate
satisfying the update as the initial point plus the sum of its increments.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given an initial point `x0`, step sizes `t_k`, and an index-dependent rule `g`
that selects the current direction from the current iterate, the subgradient method generates the
iterates by the update `x^{k+1} = x^k - t_k g_k(x^k)`. -/
def subgradient_method (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := subgradient_method g t x0 k
      xk - t k • g k xk

-- Proof sketch: unfold the recursive definition of `subgradient_method` at `0`.
/-- The subgradient-method sequence starts at the prescribed initial point. -/
theorem subgradient_method_zero (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) :
    subgradient_method g t x0 0 = x0 := by
  -- The base case is exactly the defining value of the recursive sequence.
  rfl

-- Proof sketch: unfold the recursive definition of `subgradient_method` at `k + 1`.
/-- One step of the subgradient method subtracts the current stepsize times the selected current
direction. -/
theorem subgradient_method_succ (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) (k : ℕ) :
    subgradient_method g t x0 (k + 1) =
      subgradient_method g t x0 k - t k • g k (subgradient_method g t x0 k) := by
  -- Unfolding the recursive clause once gives the stated update formula.
  rfl

end

open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A direction-selection rule is admissible for the subgradient method on `f` when, at each
iterate, the selected direction satisfies the Euclidean subgradient inequality for `f` at the
current iterate and the current stepsize is strictly positive. -/
def subgradient_method_is_admissible
    (f : E → ℝ) (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) : Prop :=
  ∀ k,
    let xk := subgradient_method g t x0 k;
    (∀ y, f y ≥ f xk + inner ℝ (g k xk) (y - xk)) ∧ 0 < t k

-- Proof sketch: unfold `subgradient_method_is_admissible`, set
-- `xk = subgradient_method g t x0 k`, and specialize the defining condition at the index `k`.
/-- Under the admissibility condition, the selected direction at iteration `k` satisfies the
Euclidean subgradient inequality for `f` at the current iterate. -/
theorem subgradient_method_subgradient_inequality
    {f : E → ℝ} {g : ℕ → E → E} {t : ℕ → ℝ} {x0 : E}
    (h : subgradient_method_is_admissible f g t x0) (k : ℕ) :
    ∀ y,
      f y ≥
        f (subgradient_method g t x0 k) +
          inner ℝ (g k (subgradient_method g t x0 k))
            (y - subgradient_method g t x0 k) :=
  by
  -- Specializing admissibility at `k` exposes the conjunction for the current iterate.
  exact (h k).1

-- Proof sketch: unfold `subgradient_method_is_admissible` and read off the positivity clause at
-- the index `k`.
/-- Under the admissibility condition, every stepsize in the subgradient method is strictly
positive. -/
theorem subgradient_method_stepsize_pos
    {f : E → ℝ} {g : ℕ → E → E} {t : ℕ → ℝ} {x0 : E}
    (h : subgradient_method_is_admissible f g t x0) (k : ℕ) :
    0 < t k := by
  -- The positivity clause is the second component of admissibility at index `k`.
  exact (h k).2

end

section

variable {n : ℕ}

/-- One coordinatewise subgradient step with stepsize `α`. -/
def subgradient_step
    (x g : Fin n → ℝ)
    (α : ℝ) : Fin n → ℝ :=
  fun i ↦ x i - α * g i

end

namespace ReasLib.Optimization.Subgradient

open scoped BigOperators
open ReasLib.Analysis.Convex (is_subgradient_on)

variable {n : ℕ}

/-- Evaluating a subgradient step at coordinate `i` subtracts the stepsize times the direction at that coordinate. -/
theorem step_apply
    (x g : Fin n → ℝ)
    (α : ℝ)
    (i : Fin n) :
    _root_.subgradient_step x g α i = x i - α * g i :=
  rfl

/-- `IsMethodSequence f α x g` means that `x` evolves by the subgradient method for
`f` with stepsizes `α` and chosen subgradients `g`. -/
def IsMethodSequence
    (f : (Fin n → ℝ) → ℝ)
    (α : ℕ → ℝ)
    (x g : ℕ → Fin n → ℝ) : Prop :=
  ∀ t : ℕ,
    is_subgradient_on f Set.univ (x t) (g t) ∧
      x (t + 1) = _root_.subgradient_step (x t) (g t) (α t)

/-- Unfolding `IsMethodSequence` gives the stagewise subgradient condition together with
the update rule. -/
theorem isMethodSequence_iff
    (f : (Fin n → ℝ) → ℝ)
    (α : ℕ → ℝ)
    (x g : ℕ → Fin n → ℝ) :
    IsMethodSequence f α x g ↔
      ∀ t : ℕ,
        is_subgradient_on f Set.univ (x t) (g t) ∧
          x (t + 1) = _root_.subgradient_step (x t) (g t) (α t) :=
  Iff.rfl

namespace IsMethodSequence

/-- Each chosen direction in a subgradient method sequence is a subgradient at the current
iterate. -/
theorem isSubgradientAt
    {f : (Fin n → ℝ) → ℝ}
    {α : ℕ → ℝ}
    {x g : ℕ → Fin n → ℝ}
    (hmethod : IsMethodSequence f α x g)
    (t : ℕ) :
    is_subgradient_on f Set.univ (x t) (g t) :=
  (hmethod t).1

/-- Each iterate after the initial point is obtained from the previous iterate by one
subgradient step. -/
theorem step_eq
    {f : (Fin n → ℝ) → ℝ}
    {α : ℕ → ℝ}
    {x g : ℕ → Fin n → ℝ}
    (hmethod : IsMethodSequence f α x g)
    (t : ℕ) :
    x (t + 1) = _root_.subgradient_step (x t) (g t) (α t) :=
  (hmethod t).2

end IsMethodSequence

/-- One subgradient step is the old iterate plus the increment
`(-α) • g`. -/
lemma step_eq_add_neg_smul
    (x g : Fin n → ℝ)
    (α : ℝ) :
    _root_.subgradient_step x g α = x + (-α) • g := by
  -- Rewrite the coordinatewise subtraction into vector-addition form.
  ext i
  simp [_root_.subgradient_step, sub_eq_add_neg]

/-- Iterating the update rule produces the initial point plus the sum of
all past subgradient increments. -/
lemma iterate_eq_initial_add_sum
    (α : ℕ → ℝ)
    (x g : ℕ → Fin n → ℝ)
    (hstep : ∀ t : ℕ, x (t + 1) = _root_.subgradient_step (x t) (g t) (α t)) :
    ∀ t : ℕ, x t = x 0 + ∑ i ∈ Finset.range t, (-α i) • g i := by
  intro t
  induction t with
  | zero =>
      -- At time `0` there are no increments yet.
      simp
  | succ t ih =>
      -- One more step appends the next increment to the partial sum.
      calc
        x (t + 1) = _root_.subgradient_step (x t) (g t) (α t) := hstep t
        _ = x t + (-α t) • g t := step_eq_add_neg_smul (x t) (g t) (α t)
        _ = x 0 + ∑ i ∈ Finset.range (t + 1), (-α i) • g i := by
          rw [ih]
          rw [Finset.sum_range_succ]
          abel

end ReasLib.Optimization.Subgradient
