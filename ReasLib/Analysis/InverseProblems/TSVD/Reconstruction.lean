/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ReconstructionFamily

/-!
# Cutoff updates for truncated singular value reconstruction

Increasing a positive cutoff from `m - 1` to `m` adds one mode, whose right
singular vector is orthogonal to the previous reconstruction.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

open scoped BigOperators

namespace TsvdEstimation

universe u v

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable {K : ℕ → H →L[ℝ] F}
variable {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
variable {h_length : ∀ n, (S n).length = ⊤}
variable {Rtsvd : ℕ → ℕ → F →L[ℝ] H}
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd) (n : ℕ)

include h_tsvd

/-- Increasing a positive TSVD cutoff from `m - 1` to `m` adds the contribution
of singular mode `m - 1` to the reconstruction of `g`. -/
theorem tsvdReconstructionStep_apply
    {m : ℕ} (hm : 0 < m) (g : F) :
    Rtsvd n m g =
      Rtsvd n (m - 1) g +
        (((1 / (S n).singularValue ((S n).natIndex (h_length n) (m - 1))) *
            inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) g) •
          ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hsum := (isTsvdReconstructionFamily_iff K S h_length Rtsvd).mp h_tsvd
  rw [hsum n k.succ g, Finset.sum_range_succ]
  simp only [Nat.succ_sub_one]
  rw [← hsum n k g]

/-- For a positive cutoff `m`, the TSVD reconstruction with cutoff `m - 1`
is orthogonal to the right singular vector of mode `m - 1`. -/
theorem inner_stepMode_reconstructionPrev_eq_zero
    {m : ℕ} (_hm : 0 < m) (g : F) :
    inner ℝ
      ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H)
      (Rtsvd n (m - 1) g) = 0 := by
  -- Expand the predecessor truncation and kill each summand by orthogonality.
  rw [(isTsvdReconstructionFamily_iff K S h_length Rtsvd).mp h_tsvd n (m - 1) g, inner_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_lt : i < m - 1 := Finset.mem_range.mp hi
  have hij :
      (S n).natIndex (h_length n) (m - 1) ≠ (S n).natIndex (h_length n) i := by
    intro hEq
    exact (ne_of_lt ((S n).natIndex_strictMono (h_length n) hi_lt)) hEq.symm
  have horth :
      inner ℝ
        ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H)
        ((S n).rightBasis ((S n).natIndex (h_length n) i) : H) = 0 := by
    simpa using (S n).rightBasis.orthonormal.inner_eq_zero hij
  simp [inner_smul_right, horth]

end

end TsvdEstimation
