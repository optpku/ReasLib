/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Conjugation
public import ReasLib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Vanishing of the adjugate and corank -/

public section

open Fintype

/-- Count zero entries by removing the support. -/
theorem Fintype.card_zero_eq_card_sub_card_ne_zero {ι R : Type*} [Fintype ι]
    [Zero R] [DecidableEq R] (d : ι → R) :
    card {i // d i = 0} = card ι - card {i // d i ≠ 0} := by
  simpa only [not_ne_iff] using card_subtype_compl (fun i => d i ≠ 0)

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- For a nonempty square matrix the adjugate is zero exactly when its
kernel has dimension at least two. -/
theorem adjugate_eq_zero_iff_rank_add_one_lt [Nonempty ι] (A : Matrix ι ι K) :
    A.adjugate = 0 ↔ A.rank + 1 < card ι := by
  let : DecidableEq K := Classical.typeDecidableEq _
  obtain ⟨L, L', d, hd⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hunit (B : Matrix ι ι K) (hB : B.det = 1) : IsUnit B.adjugate := by
    have h : IsUnit B.det := hB.symm ▸ isUnit_one
    rw [adjugate_eq_det_smul_inv h, hB, one_smul]
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (mul_nonsing_inv B h))
  have hL := TransvectionStruct.det_toMatrix_prod L
  have hL' := TransvectionStruct.det_toMatrix_prod L'
  rw [hd, adjugate_mul_distrib, adjugate_mul_distrib,
    (hunit _ hL').mul_right_eq_zero, (hunit _ hL).mul_left_eq_zero,
    rank_mul_eq_left_of_det_ne_zero _ _ (hL' ▸ one_ne_zero),
    rank_mul_eq_right_of_det_ne_zero _ _ (hL ▸ one_ne_zero),
    rank_diagonal, adjugate_diagonal]
  rw [show card {i // d i ≠ 0} + 1 < card ι ↔ 1 < card {i // d i = 0} by
    rw [Fintype.card_zero_eq_card_sub_card_ne_zero d]; omega, Fintype.one_lt_card_iff]
  constructor
  · intro h
    have hzero (i : ι) : ∃ j ∈ Finset.univ.erase i, d j = 0 := by
      apply Finset.prod_eq_zero_iff.mp
      simpa only [diagonal_apply_eq, zero_apply] using congrArg (fun M => M i i) h
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j, -, hj⟩ := hzero i
    obtain ⟨k, hk, hd⟩ := hzero j
    exact ⟨⟨k, hd⟩, ⟨j, hj⟩, fun he => (Finset.mem_erase.mp hk).1 (congrArg Subtype.val he)⟩
  · rintro ⟨j, k, hjk⟩
    ext i l
    by_cases h : i = l
    · subst l
      rw [diagonal_apply_eq, zero_apply, Finset.prod_eq_zero_iff]
      by_cases hj : j.val = i
      · exact ⟨k, Finset.mem_erase.mpr ⟨fun hk => hjk (Subtype.ext (hj.trans hk.symm)),
          Finset.mem_univ _⟩, k.property⟩
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, j.property⟩
    · exact diagonal_apply_ne _ h

/-- In corank one the columns of the adjugate span the kernel. -/
theorem range_adjugate_eq_ker {A : Matrix ι ι K} (hr : A.rank + 1 = card ι) :
    LinearMap.range A.adjugate.mulVecLin = LinearMap.ker A.mulVecLin := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd : A.det = 0 := by
    by_contra hd
    have := rank_of_det_ne_zero hd
    omega
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨y, rfl⟩
    change A *ᵥ (A.adjugate *ᵥ y) = 0
    rw [mulVec_mulVec, mul_adjugate, hd, zero_smul, zero_mulVec]
  · rw [finrank_matrix_kernel_eq_card_sub_rank, ← rank]
    have hpos : 0 < A.adjugate.rank := by
      rw [Nat.pos_iff_ne_zero, ne_eq, rank_eq_zero_iff,
        adjugate_eq_zero_iff_rank_add_one_lt]
      omega
    omega

/-- The adjugate annihilates the kernel in every other rank. -/
theorem adjugate_mulVec_eq_zero_of_rank_add_one_ne {A : Matrix ι ι K}
    (hr : A.rank + 1 ≠ card ι) {x : ι → K} (hx : A *ᵥ x = 0) : A.adjugate *ᵥ x = 0 := by
  by_cases hfull : A.rank = card ι
  · have hzero := (mulVec_injective_iff_rank_eq_card A).mpr hfull (hx.trans (mulVec_zero A).symm)
    rw [hzero, mulVec_zero]
  have hle := A.rank_le_card_width
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [A.adjugate_eq_zero_iff_rank_add_one_lt.mpr (by omega), zero_mulVec]

/-- For a matrix of corank one the conjugate transpose of the adjugate
takes each nonzero kernel vector to a nonzero vector in the left kernel. -/
theorem conjTranspose_adjugate_mulVec_ne_zero
    [PartialOrder K] [StarRing K] [StarOrderedRing K] [IsProperStar K]
    {A : Matrix ι ι K} (hr : A.rank + 1 = card ι) {x : ι → K}
    (hx : x ≠ 0) (hxA : A *ᵥ x = 0) : A.adjugateᴴ *ᵥ x ≠ 0 := by
  have hx' : x ∈ LinearMap.range A.adjugate.mulVecLin := by
    rw [range_adjugate_eq_ker hr]
    exact hxA
  obtain ⟨y, hy⟩ := hx'
  intro h
  apply hx
  rw [← hy] at h ⊢
  apply (conjTranspose_mul_self_mulVec_eq_zero A.adjugate y).mp
  rw [← mulVec_mulVec]
  exact h

end Matrix
