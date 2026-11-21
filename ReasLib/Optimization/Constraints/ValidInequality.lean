module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

open scoped Matrix

public section

/-- A linear inequality `c ⬝ᵥ x ≤ δ` is valid for `P` when it holds for every point `x ∈ P`. -/
def is_valid_inequality {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (c : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x : ι → ℝ⦄, x ∈ P → c ⬝ᵥ x ≤ δ

/-- The validity predicate unfolds to its pointwise inequality condition on `P`. -/
theorem is_valid_inequality_iff
    {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {c : ι → ℝ} {δ : ℝ} :
    is_valid_inequality P c δ ↔ ∀ ⦃x : ι → ℝ⦄, x ∈ P → c ⬝ᵥ x ≤ δ := by
  rfl
