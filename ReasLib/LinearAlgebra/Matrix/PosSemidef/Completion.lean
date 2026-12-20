/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive semidefinite completion of block matrices

A real symmetric block matrix with positive definite leading block `A` and
upper-right block `B` has a positive semidefinite completion that preserves
the leading columns. Choosing the lower-right block to be `Bᵀ * A⁻¹ * B`
makes the Schur complement of `A` zero, so the block positivity criterion
applies.
-/

public section

open scoped Matrix

namespace Matrix

/-- A finite real symmetric block matrix with a positive-definite leading block admits a
positive-semidefinite completion that preserves every entry of the leading columns. -/
lemma exists_posSemidef_completion_of_posDef_toBlocks
    {ι κ : Type*} [Finite ι] [Finite κ]
    (W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (hWsymm : Wᵀ = W)
    (hApos : W.toBlocks₁₁.PosDef) :
    ∃ Z : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ,
      Z.PosSemidef ∧ ∀ i j, Z i (Sum.inl j) = W i (Sum.inl j) := by
  classical
  have := Fintype.ofFinite ι
  let A : Matrix ι ι ℝ := W.toBlocks₁₁
  let B : Matrix ι κ ℝ := W.toBlocks₁₂
  have hAposLocal : A.PosDef := hApos
  have := hAposLocal.isUnit.invertible
  let D : Matrix κ κ ℝ := Bᴴ * A⁻¹ * B
  let Z : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks A B Bᴴ D
  have hSchur : (D - Bᴴ * A⁻¹ * B).PosSemidef := by
    -- The chosen lower-right block makes the Schur complement identically zero.
    simpa [D] using (Matrix.PosSemidef.zero : (0 : Matrix κ κ ℝ).PosSemidef)
  have hZpsd : Z.PosSemidef := by
    -- Apply the block positive-semidefinite criterion to the zero Schur complement.
    exact (Matrix.PosDef.fromBlocks₁₁ B D hAposLocal).2 hSchur
  refine ⟨Z, hZpsd, ?_⟩
  intro i j
  rcases i with i | i
  · -- The upper block column is copied definitionally.
    rfl
  · -- Symmetry identifies the copied conjugate-transpose block with the old lower block.
    have hentry := congr_fun (congr_fun hWsymm (Sum.inl j)) (Sum.inr i)
    simpa [Z, B, Matrix.toBlocks₁₂, Matrix.transpose_apply, Matrix.conjTranspose_apply]
      using hentry.symm

end Matrix
