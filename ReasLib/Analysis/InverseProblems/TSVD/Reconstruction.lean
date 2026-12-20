/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ReconstructionFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Omitted singular modes have zero left-basis
coefficient after applying `K n` to the `m`-term TSVD reconstruction. -/
lemma inner_omittedMode_forwardReconstruction_eq_zero
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (n : ℕ)
    (g : F)
    {m i : ℕ}
    (hi : m ≤ i) :
    inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F)
      (K n (Rtsvd n m g)) = 0 := by
  -- Rewrite the finite TSVD reconstruction and kill each earlier mode by
  -- left-basis orthogonality against the omitted index `i`.
  rw [(isTsvdReconstructionFamily_iff K S h_length Rtsvd).mp h_tsvd n m g,
    map_sum, inner_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hk_lt : k < m := Finset.mem_range.mp hk
  have hki_lt : k < i := lt_of_lt_of_le hk_lt hi
  have hidx_ne :
      (S n).natIndex (h_length n) i ≠ (S n).natIndex (h_length n) k := by
    exact ne_of_gt ((S n).natIndex_strictMono (h_length n) hki_lt)
  rw [ContinuousLinearMap.map_smul, (S n).map_right ((S n).natIndex (h_length n) k),
    smul_smul, inner_smul_right]
  have horth :
      inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F)
        ((S n).leftBasis ((S n).natIndex (h_length n) k) : F) = 0 := by
    simpa using (S n).leftBasis.orthonormal.inner_eq_zero hidx_ne
  rw [horth]
  simp

/-- Applying `K n` to the new TSVD step recovers the
corresponding left-basis data coefficient exactly. -/
private lemma stepMode_forwardImage_eq
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (n : ℕ)
    {m : ℕ}
    (hm : 0 < m)
    (g : F) :
    (K n)
      ((((1 / (S n).singularValue ((S n).natIndex (h_length n) (m - 1))) *
            inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) g) •
          ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H))) =
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) g) •
        ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  have hs_ne : (S n).singularValue j ≠ 0 := ne_of_gt ((S n).singularValue_pos j)
  have hscalar :
      ((1 / (S n).singularValue j) * inner ℝ ((S n).leftBasis j : F) g) *
          (S n).singularValue j =
        inner ℝ ((S n).leftBasis j : F) g := by
    field_simp [hs_ne]
  -- Collapse the singular-value denominator against `K n` applied to the new
  -- right-basis mode.
  rw [ContinuousLinearMap.map_smul, (S n).map_right j, smul_smul]
  simpa [j] using congrArg (fun t : ℝ ↦ t • ((S n).leftBasis j : F)) hscalar

/-- After adding the `m`th TSVD mode, the current
residual has zero coefficient in that left singular direction. -/
private lemma currentResidual_stepModeCoeff_eq_zero
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (n : ℕ)
    {m : ℕ}
    (hm : 0 < m)
    (g : F) :
    inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
      (K n (Rtsvd n m g) - g) = 0 := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let v : F := ((S n).leftBasis j : F)
  have hprev_zero :
      inner ℝ v (K n (Rtsvd n (m - 1) g)) = 0 := by
    simpa [v, j] using
      inner_omittedMode_forwardReconstruction_eq_zero
        (K := K) (S := S) (h_length := h_length) (Rtsvd := Rtsvd)
        (h_tsvd := h_tsvd) (n := n) (g := g) (m := m - 1) (i := m - 1)
        (Nat.le_refl _)
  have himage :
      K n (Rtsvd n m g) =
        K n (Rtsvd n (m - 1) g) + (inner ℝ v g) • v := by
    -- Rewrite the new TSVD step before subtracting the datum.
    rw [tsvdReconstructionStep_apply h_tsvd n hm g]
    rw [ContinuousLinearMap.map_add, stepMode_forwardImage_eq
      (K := K) (S := S) (h_length := h_length) (n := n) hm g]
  have hv_norm : ‖v‖ = 1 := by
    simpa [v] using (S n).leftBasis.orthonormal.norm_eq_one j
  have hvv : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv_norm]
    norm_num
  -- The predecessor contributes nothing in the new mode, and the step image
  -- exactly cancels the matching data coefficient.
  calc
    inner ℝ v (K n (Rtsvd n m g) - g)
        = inner ℝ v (K n (Rtsvd n (m - 1) g)) + inner ℝ v ((inner ℝ v g) • v) -
            inner ℝ v g := by
              rw [himage, inner_sub_right, inner_add_right]
    _ = 0 := by
          rw [hprev_zero, inner_smul_right, hvv]
          ring

/-- The predecessor residual carries the negative data
coefficient in the newly added left singular mode. -/
private lemma previousResidual_stepModeCoeff_eq_negData
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (n : ℕ)
    {m : ℕ}
    (hm : 0 < m)
    (g : F) :
    inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
      (K n (Rtsvd n (m - 1) g) - g) =
        -inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
          g := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let v : F := ((S n).leftBasis j : F)
  have hprev_zero :
      inner ℝ v (K n (Rtsvd n (m - 1) g)) = 0 := by
    simpa [v, j] using
      inner_omittedMode_forwardReconstruction_eq_zero
        (K := K) (S := S) (h_length := h_length) (Rtsvd := Rtsvd)
        (h_tsvd := h_tsvd) (n := n) (g := g) (m := m - 1) (i := m - 1)
        (Nat.le_refl _)
  -- The predecessor reconstruction has no component in the newly added mode.
  rw [inner_sub_right, hprev_zero, zero_sub]

/-- Adding the mode at a positive cutoff `m` decreases the squared residual
for datum `g` by its squared coordinate in left singular mode `m - 1`. -/
lemma backwardResidualStep_pointwise
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (n : ℕ)
    {m : ℕ}
    (hm : 0 < m)
    (g : F) :
    ‖K n (Rtsvd n m g) - g‖ ^ 2 -
        ‖K n (Rtsvd n (m - 1) g) - g‖ ^ 2 =
      -(inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
          g) ^ 2 := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let v : F := ((S n).leftBasis j : F)
  let r : F := K n (Rtsvd n m g) - g
  let coeff : ℝ := inner ℝ v g
  have hv_norm : ‖v‖ = 1 := by
    simpa [v] using (S n).leftBasis.orthonormal.norm_eq_one j
  have horth : inner ℝ v r = 0 := by
    simpa [r, v, coeff, j] using
      currentResidual_stepModeCoeff_eq_zero
        (K := K) (S := S) (h_length := h_length)
        (Rtsvd := Rtsvd) (h_tsvd := h_tsvd) (n := n) hm g
  have hprev :
      K n (Rtsvd n (m - 1) g) - g = r + (-coeff) • v := by
    -- Rewrite the predecessor residual through the current residual plus the
    -- missing mode coefficient.
    dsimp [r, coeff]
    have himage :
        K n (Rtsvd n m g) =
          K n (Rtsvd n (m - 1) g) +
            (inner ℝ v g) • v := by
      rw [tsvdReconstructionStep_apply h_tsvd n hm g]
      rw [ContinuousLinearMap.map_add, stepMode_forwardImage_eq
        (K := K) (S := S) (h_length := h_length) (n := n) hm g]
    rw [himage]
    simp [r, coeff, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hprev_norm :
      ‖r + (-coeff) • v‖ ^ 2 = ‖r‖ ^ 2 + coeff ^ 2 := by
    have horth' : inner ℝ r ((-coeff) • v) = 0 := by
      rw [inner_smul_right, real_inner_comm, horth]
      simp
    calc
      ‖r + (-coeff) • v‖ ^ 2 = ‖r‖ ^ 2 + ‖(-coeff) • v‖ ^ 2 := by
        simpa [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r ((-coeff) • v) horth'
      _ = ‖r‖ ^ 2 + (-coeff) ^ 2 := by
            rw [norm_smul, hv_norm]
            simp [pow_two, Real.norm_eq_abs]
      _ = ‖r‖ ^ 2 + coeff ^ 2 := by ring
  have hcurr :
      K n (Rtsvd n m g) - g = r := by
    rfl
  -- Normalize both residuals against the orthogonal current remainder.
  calc
    ‖K n (Rtsvd n m g) - g‖ ^ 2 -
        ‖K n (Rtsvd n (m - 1) g) - g‖ ^ 2
        = ‖r‖ ^ 2 - ‖r + (-coeff) • v‖ ^ 2 := by
            rw [hcurr, hprev]
    _ = ‖r‖ ^ 2 - (‖r‖ ^ 2 + coeff ^ 2) := by rw [hprev_norm]
    _ = -(coeff ^ 2) := by ring
    _ = -(inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
            g) ^ 2 := by
          simp [coeff, v, j]

end

end TsvdEstimation
