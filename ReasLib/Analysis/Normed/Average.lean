module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Algebra.Module.Basic

/-!
# Full-history normalized averaging

Normalized coefficients for averaging over a full finite prefix together with the induced
averaged sequence: each coefficient is a numerator divided by the sum of all numerators over
the prefix, and the sequence entry at `k` is the finite conic combination of the history with
these coefficients.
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
