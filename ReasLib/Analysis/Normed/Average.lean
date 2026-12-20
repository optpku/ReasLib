/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Full-history and half-history normalized averaging

Normalized coefficients for averaging over a full finite prefix or the closed half-history
window `[k / 2, k]`, together with the induced averaged sequences. Each coefficient is a
numerator divided by the sum of all numerators over the corresponding window, and the
sequence entry at `k` is the finite conic combination of that history with these coefficients.
-/

universe u v

open scoped BigOperators

noncomputable section

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]

/-- The normalized full-history weight over `Fin (k + 1)`: the entry at `n` is
`(γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖`. -/
public noncomputable def full_averaging_weight (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ)
    (n : Fin (k + 1)) : ℝ :=
  (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖

/-- Evaluating the normalized full-history weight at `n` gives
`(γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖`. -/
public theorem full_averaging_weight_eq
    (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) (n : Fin (k + 1)) :
    full_averaging_weight γ g k n =
      (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖ := by
  rfl

/-- The full-history averaged iterate: at index `k` the value is the finite weighted sum
`∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n`. -/
public noncomputable def full_averaging_sequence (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) :
    ℕ → E :=
  fun k ↦ ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n

/-- Evaluating the full-history averaged iterate at `k` gives the finite weighted sum of the
first `k + 1` terms with the normalized full-history weights. -/
public theorem full_averaging_sequence_apply
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) :
    full_averaging_sequence x γ g k =
      ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n := by
  rfl

/-- The normalized half-history weight at any natural index `n` is `γ n / ‖g n‖` divided by
the sum of `γ j / ‖g j‖` over the closed window `[k / 2, k]`. -/
public noncomputable def partial_averaging_weight
    (γ : ℕ → ℝ) (g : ℕ → G) (k n : ℕ) : ℝ :=
  (γ n / ‖g n‖) /
    Finset.sum (Finset.Icc (k / 2) k) fun j ↦ γ j / ‖g j‖

/-- Evaluating the normalized half-history weight at `n` gives the quotient with denominator
equal to the sum of the norm-scaled weights over `[k / 2, k]`. -/
public theorem partial_averaging_weight_eq
    (γ : ℕ → ℝ) (g : ℕ → G) (k n : ℕ) :
    partial_averaging_weight γ g k n =
      (γ n / ‖g n‖) / Finset.sum (Finset.Icc (k / 2) k) (fun j ↦ γ j / ‖g j‖) := by
  rfl

/-- The half-history averaged sequence at `k` is the sum of the iterates over `[k / 2, k]`
with their normalized norm-scaled weights. -/
public noncomputable def partial_averaging_sequence
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) : ℕ → E :=
  fun k ↦
    Finset.sum (Finset.Icc (k / 2) k) fun n ↦ partial_averaging_weight γ g k n • x n

/-- Evaluating the half-history averaged sequence at `k` gives the weighted sum over the
closed window `[k / 2, k]`. -/
public theorem partial_averaging_sequence_apply
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) :
    partial_averaging_sequence x γ g k =
      Finset.sum (Finset.Icc (k / 2) k) fun n ↦ partial_averaging_weight γ g k n • x n := by
  rfl

/-- The normalized shifted-prefix average of a sequence, using the first `n + 1` terms
`u (k + 1)`. -/
public def ergodicAverage {E : Type u} [AddCommGroup E] [Module ℝ E]
    (u : ℕ → E) (n : ℕ) : E :=
  (1 / ((n : ℝ) + 1)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ u (k + 1))
