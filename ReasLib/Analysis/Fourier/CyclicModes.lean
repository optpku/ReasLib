/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Removing the zero mode from a cyclic Fourier sum

If a mass is expressed as the normalized sum of complex modes on `ZMod N` and
the zero mode equals one, subtracting `1 / N` leaves the normalized sum of the
nonzero modes. A uniform bound `A` on those modes gives the deviation bound
`((N - 1) / N) * A` by the triangle inequality.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open scoped BigOperators ZMod

namespace ZMod

/-- If the zero Fourier mode is `1`, subtracting the reciprocal of `N` from the normalized
sum of all modes on `ZMod N` leaves the normalized sum of the nonzero modes. -/
theorem sub_inv_card_eq_inv_mul_sum_erase
    (N : ℕ) [NeZero N] (mass : ℂ) (fourierTerm : ZMod N → ℂ)
    (hmass : mass = (N : ℂ)⁻¹ * ∑ k : ZMod N, fourierTerm k)
    (hzero : fourierTerm (0 : ZMod N) = 1) :
    mass - ((N : ℝ)⁻¹ : ℂ) =
      (N : ℂ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : ZMod N), fourierTerm k := by
  have hNinv : ((N : ℝ)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
    simp only [Complex.ofReal_natCast]
  -- Split off the zero mode and cancel its uniform contribution.
  have hsum : (∑ k : ZMod N, fourierTerm k) =
      fourierTerm 0 + ∑ k ∈ Finset.univ.erase (0 : ZMod N), fourierTerm k := by
    simpa only [add_comm] using
      (Finset.sum_erase_add (s := Finset.univ) (f := fourierTerm)
        (Finset.mem_univ (0 : ZMod N))).symm
  rw [hmass, hNinv, hsum, hzero, mul_add, mul_one, add_sub_cancel_left]

/-- If each nonzero Fourier mode on `ZMod N` has norm at most `A`, their sum has norm at most
`(N - 1) * A`. -/
theorem norm_sum_erase_zero_le
    (N : ℕ) [NeZero N] (A : ℝ) (fourierTerm : ZMod N → ℂ)
    (hbound : ∀ ⦃k : ZMod N⦄, k ≠ 0 → ‖fourierTerm k‖ ≤ A) :
    ‖∑ k ∈ Finset.univ.erase (0 : ZMod N), fourierTerm k‖ ≤ (N - 1 : ℝ) * A := by
  have hsum_bound :
      ‖∑ k ∈ Finset.univ.erase (0 : ZMod N), fourierTerm k‖ ≤
        ∑ k ∈ Finset.univ.erase (0 : ZMod N), A := by
    -- Apply the triangle inequality, then bound each nonzero mode.
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro k hk
    exact hbound (Finset.mem_erase.mp hk).1
  have hOneLe : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  calc
    ‖∑ k ∈ Finset.univ.erase (0 : ZMod N), fourierTerm k‖
      ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod N), A := hsum_bound
    _ = (N - 1 : ℝ) * A := by
          -- Erasing zero leaves exactly `N - 1` modes.
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card, Nat.cast_sub hOneLe, Nat.cast_one]

/-- If the deviation from the reciprocal of `N` is `(N : ℂ)⁻¹` times a remainder of norm at
most `(N - 1) * A`, the deviation has norm at most `((N - 1) / N) * A`. -/
theorem norm_sub_inv_card_le_of_eq_inv_mul
    (N : ℕ) [NeZero N] (mass remainder : ℂ) (A : ℝ)
    (hdeviation : mass - ((N : ℝ)⁻¹ : ℂ) = (N : ℂ)⁻¹ * remainder)
    (hbound : ‖remainder‖ ≤ (N - 1 : ℝ) * A) :
    ‖mass - ((N : ℝ)⁻¹ : ℂ)‖ ≤ ((N - 1 : ℝ) / N) * A := by
  -- Multiply the remainder estimate by the norm of the inverse normalizer.
  rw [hdeviation, norm_mul]
  calc
    ‖(N : ℂ)⁻¹‖ * ‖remainder‖ ≤ ‖(N : ℂ)⁻¹‖ * ((N - 1 : ℝ) * A) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ((N - 1 : ℝ) / N) * A := by
          rw [norm_inv, Complex.norm_natCast, div_eq_mul_inv, ← mul_assoc,
            mul_comm (N : ℝ)⁻¹ (N - 1)]

end ZMod
