/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.OrderedSpectrum
public import Mathlib.Analysis.Matrix.Order

/-! # Fischer and Hadamard inequalities over the reals and complexes -/

public section

open scoped ComplexOrder
namespace Matrix.PosSemidef

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Fischer's inequality follows by comparing a Schur complement with its diagonal block.
The blocks may have different sizes and the matrix may be singular. -/
theorem norm_det_le_mul_diag_blocks [DecidableEq m] [DecidableEq n] [d : DecidableEq (m ⊕ n)]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (h : A.PosSemidef) :
    ‖A.det‖ ≤ ‖A.toBlocks₁₁.det‖ * ‖A.toBlocks₂₂.det‖ := by
  obtain rfl : d = instDecidableEqSum := Subsingleton.elim ..
  by_cases hd : A.det = 0
  · rw [hd, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq : A.toBlocks₂₂.PosDef :=
    (h.posDef_iff_det_ne_zero.mpr hd).submatrix Sum.inr_injective
  let := hq.isUnit.invertible
  have hh : (fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).PosSemidef :=
    (fromBlocks_toBlocks A).symm ▸ h
  have he := (isHermitian_fromBlocks_iff.mp hh.isHermitian).2.1
  rw [← he] at hh
  have hb := (hq.fromBlocks₂₂ _ _).mp hh
  have hc := hb.norm_det_le_of_sub_posSemidef (B := A.toBlocks₁₁)
    (by rw [sub_sub_cancel]; exact hq.inv.posSemidef.mul_mul_conjTranspose_same _)
  conv_lhs => rw [← fromBlocks_toBlocks A, det_fromBlocks₂₂, ← he, invOf_eq_nonsing_inv, norm_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

private theorem norm_det_le_prod_fin {k : ℕ} {A : Matrix (Fin k) (Fin k) 𝕜}
    (h : A.PosSemidef) : ‖A.det‖ ≤ ∏ i, ‖A i i‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e := @finSumFinEquiv k 1
    let B := A.submatrix e e
    have hb : B.PosSemidef := h.submatrix _
    rw [← det_submatrix_equiv_self e, Fin.prod_univ_add]
    refine hb.norm_det_le_mul_diag_blocks.trans (mul_le_mul (ih (hb.submatrix Sum.inl)) ?_
      (norm_nonneg _) (by positivity))
    simp [toBlocks₂₂, B, e]

/-- Hadamard's diagonal bound for a positive semidefinite matrix on any finite index set. -/
theorem norm_det_le_prod_diag [DecidableEq n] {A : Matrix n n 𝕜} (h : A.PosSemidef) :
    ‖A.det‖ ≤ ∏ i, ‖A i i‖ := by
  let e := (Fintype.equivFin n).symm
  rw [← det_submatrix_equiv_self e, ← Equiv.prod_comp e]
  exact norm_det_le_prod_fin (h.submatrix e)

end Matrix.PosSemidef

end
