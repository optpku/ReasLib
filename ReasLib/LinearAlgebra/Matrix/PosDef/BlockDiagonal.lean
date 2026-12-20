/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive definiteness of block diagonal matrices

The quadratic form of a real matrix with two diagonal blocks and zero
off-diagonal blocks is the sum of the quadratic forms on the two coordinate
summands. Such a matrix is positive semidefinite exactly when both blocks are
positive semidefinite, and positive definite exactly when both blocks are
positive definite.
-/

public section

open scoped Matrix

namespace Matrix

/-- The quadratic form of a block diagonal matrix is the sum of the two diagonal block
quadratic forms. -/
theorem dotProduct_mulVec_fromBlocks_zero_zero
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) (z : m ⊕ n → ℝ) :
    star z ⬝ᵥ ((fromBlocks A 0 0 D) *ᵥ z) =
      star (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) +
        star (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) := by
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, add_zero, zero_add]
  rfl

/-- A block diagonal matrix is positive semidefinite exactly when both diagonal blocks are
positive semidefinite. -/
theorem posSemidef_fromBlocks_zero_zero_iff
    {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).PosSemidef ↔
      A.PosSemidef ∧ D.PosSemidef := by
  constructor
  · intro h
    have hA := h.submatrix (Sum.inl : m → m ⊕ n)
    have hD := h.submatrix (Sum.inr : n → m ⊕ n)
    have hAeq :
        (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).submatrix
            (Sum.inl : m → m ⊕ n) Sum.inl = A := by
      ext i j
      rfl
    have hDeq :
        (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).submatrix
            (Sum.inr : n → m ⊕ n) Sum.inr = D := by
      ext i j
      rfl
    rw [hAeq] at hA
    rw [hDeq] at hD
    exact ⟨hA, hD⟩
  · rintro ⟨hA, hD⟩
    have hHerm :
        (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).IsHermitian := by
      apply IsHermitian.fromBlocks
      · exact hA.1
      · simp
      · exact hD.1
    -- Local instance justification (noncanonical choice): the quadratic-form sums need a Fintype enumeration of the left block because the public statement assumes only finiteness.
    letI := Fintype.ofFinite m
    -- Local instance justification (noncanonical choice): the quadratic-form sums need a Fintype enumeration of the right block because the public statement assumes only finiteness.
    letI := Fintype.ofFinite n
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, ?_⟩
    intro z
    rw [dotProduct_mulVec_fromBlocks_zero_zero]
    exact add_nonneg
      (hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (hD.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

/-- A block diagonal matrix is positive definite exactly when both diagonal blocks are positive
definite. -/
theorem posDef_fromBlocks_zero_zero_iff
    {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).PosDef ↔
      A.PosDef ∧ D.PosDef := by
  constructor
  · intro h
    have hA := h.submatrix Sum.inl_injective
    have hD := h.submatrix Sum.inr_injective
    have hAeq :
        (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).submatrix
            (Sum.inl : m → m ⊕ n) Sum.inl = A := by
      ext i j
      rfl
    have hDeq :
        (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).submatrix
            (Sum.inr : n → m ⊕ n) Sum.inr = D := by
      ext i j
      rfl
    rw [hAeq] at hA
    rw [hDeq] at hD
    exact ⟨hA, hD⟩
  · rintro ⟨hA, hD⟩
    have hHerm :
        (fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) ℝ).IsHermitian := by
      apply IsHermitian.fromBlocks
      · exact hA.1
      · simp
      · exact hD.1
    -- Local instance justification (noncanonical choice): the quadratic-form sums need a Fintype enumeration of the left block because the public statement assumes only finiteness.
    letI := Fintype.ofFinite m
    -- Local instance justification (noncanonical choice): the quadratic-form sums need a Fintype enumeration of the right block because the public statement assumes only finiteness.
    letI := Fintype.ofFinite n
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, ?_⟩
    intro z hz
    have hleft : z ∘ Sum.inl ≠ 0 ∨ z ∘ Sum.inr ≠ 0 := by
      classical
      by_cases hl : z ∘ Sum.inl = 0
      · right
        intro hr
        apply hz
        funext q
        cases q with
        | inl i => exact congrFun hl i
        | inr j => exact congrFun hr j
      · exact Or.inl hl
    rw [dotProduct_mulVec_fromBlocks_zero_zero]
    rcases hleft with hleft | hright
    · exact add_pos_of_pos_of_nonneg
        (hA.dotProduct_mulVec_pos hleft)
        (hD.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
    · exact add_pos_of_nonneg_of_pos
        (hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
        (hD.dotProduct_mulVec_pos hright)

end Matrix
