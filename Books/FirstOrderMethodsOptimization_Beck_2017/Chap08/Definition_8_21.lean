module

public import ReasLib.Analysis.Normed.Average
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Algebra.Module.Basic

-- Declarations for this item will be appended below by the statement pipeline.

universe u v

open scoped BigOperators

/- Definition 8.21: full_averaging_weight -/
#check (full_averaging_weight : ∀ {E : Type u} {G : Type v} [AddCommMonoid E] [Module ℝ E]
  [Norm G], (ℕ → ℝ) → (ℕ → G) → (k : ℕ) → (n : Fin (k + 1)) → ℝ)

/- Definition 8.21: full_averaging_weight_eq -/
#check (full_averaging_weight_eq : ∀ {E : Type u} {G : Type v} [AddCommMonoid E] [Module ℝ E]
  [Norm G] (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) (n : Fin (k + 1)),
    full_averaging_weight γ g k n =
      (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖)

/- Definition 8.21: full_averaging_sequence -/
#check (full_averaging_sequence : ∀ {E : Type u} {G : Type v} [AddCommMonoid E] [Module ℝ E]
  [Norm G], (ℕ → E) → (ℕ → ℝ) → (ℕ → G) → ℕ → E)

/- Definition 8.21: full_averaging_sequence_apply -/
#check (full_averaging_sequence_apply : ∀ {E : Type u} {G : Type v} [AddCommMonoid E]
  [Module ℝ E] [Norm G] (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ),
    full_averaging_sequence x γ g k =
      ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n)
