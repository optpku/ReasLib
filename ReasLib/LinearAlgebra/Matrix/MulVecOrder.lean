/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Row restrictions of matrix inequalities

Restricting a matrix and its right-hand side to a set of rows gives the subsystem
of `A *ᵥ x ≤ b` indexed by those rows. Taking the complement gives the inequalities
that remain after deleting a set of rows. For real matrices, casting the column
dimension along an equality is equivalent to casting the test vector back along
the inverse equality.
-/

open scoped BigOperators Matrix

@[expose] public section

universe u

namespace Matrix

/-- The matrix inequality restricted to the rows in `S` holds exactly when each
row in `S` satisfies its inequality in the full system. -/
theorem mulVec_le_iff_forall_mem
    {ι κ R : Type*} [Fintype κ] [NonUnitalNonAssocSemiring R] [LE R]
    (A : Matrix ι κ R) (b : ι → R) (S : Set ι) (x : κ → R) :
    A.submatrix (Subtype.val : S → ι) id *ᵥ x ≤ b ∘ (Subtype.val : S → ι) ↔
      ∀ i ∈ S, (A *ᵥ x) i ≤ b i := by
  constructor
  · intro hx i hi
    exact hx ⟨i, hi⟩
  · intro hx i
    exact hx i.val i.property

/-- Deleting the rows in `I` from `A *ᵥ x ≤ b` gives the subsystem formed by
restricting both the matrix and the right-hand side to the complementary rows.
Its inequalities hold exactly when every row outside `I` satisfies its bound. -/
theorem mulVec_le_iff_forall_not_mem
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin m))
    (x : Fin n → ℝ) :
    A.submatrix (Subtype.val : {i // i ∈ Iᶜ} → Fin m) id *ᵥ x ≤
        b ∘ (Subtype.val : {i // i ∈ Iᶜ} → Fin m) ↔
      ∀ j : Fin m, j ∉ I → (A *ᵥ x) j ≤ b j :=
  mulVec_le_iff_forall_mem A b Iᶜ x

/-- Transporting a fixed-column matrix across a dimension equality is
equivalent to transporting the test vector back across the inverse equality. -/
lemma cast_mulVec_le_iff
    {ι : Type*}
    {p q : ℕ}
    (h : p = q)
    (A : Matrix ι (Fin p) ℝ)
    (b : ι → ℝ)
    (x : Fin q → ℝ) :
    cast (congrArg (fun t ↦ Matrix ι (Fin t) ℝ) h) A *ᵥ x ≤ b ↔
      A *ᵥ cast (congrArg (fun t ↦ Fin t → ℝ) h.symm) x ≤ b := by
  -- Both feasibility propositions are definitionally identical after eliminating the cast.
  cases h
  rfl

end Matrix
