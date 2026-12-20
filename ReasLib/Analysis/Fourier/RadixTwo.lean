/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Matrix
public import ReasLib.Data.Fin.Split

/-!
# Radix-two discrete Fourier transforms

A transform of length `2m` splits into transforms of the even and odd
subsequences. The two output halves add and subtract the same
Fourier-root-weighted odd coordinates. Recursing on this split computes
the unnormalized discrete Fourier transform at length `2^k` and uses
`(2^k * k) / 2` twiddle multiplications, counting one per butterfly.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped BigOperators

namespace Matrix

/-- Squaring the cyclic Fourier root of length `2 * m` gives the root of length `m`,
for nonzero `m`. -/
theorem cyclicFourierRoot_two_mul_sq (m : ℕ) [NeZero m] :
    cyclicFourierRoot (2 * m) ^ 2 = cyclicFourierRoot m := by
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne m)
  rw [cyclicFourierRoot_eq_exp (2 * m), cyclicFourierRoot_eq_exp m, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hm]

/-- For nonzero `m`, shifting a power of the cyclic Fourier root of length `2 * m`
by the half-period `m` negates it. -/
theorem cyclicFourierRoot_two_mul_half_shift (m : ℕ) [NeZero m] (k : ℕ) :
    cyclicFourierRoot (2 * m) ^ (m + k) = -cyclicFourierRoot (2 * m) ^ k := by
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne m)
  have hmShift : cyclicFourierRoot (2 * m) ^ m = (-1 : ℂ) := by
    rw [cyclicFourierRoot_eq_exp, ← Complex.exp_nat_mul]
    have hexp :
        (m : ℂ) * (-Complex.I * 2 * Real.pi / (2 * m : ℕ)) = -(Real.pi * Complex.I) := by
      push_cast
      field_simp [hm]
    rw [hexp, Complex.exp_neg_pi_mul_I]
  rw [pow_add, hmShift, neg_one_mul]

/-- In the first half of the unnormalized transform of a signal of length `2 * m`,
each coordinate adds the transforms of the even and odd subsequences, with the odd term
weighted by the corresponding power of the length-`2 * m` Fourier root. -/
theorem firstHalf_unnormalizedDFT_apply (m : ℕ) [NeZero m] (f : Fin (2 * m) → ℂ) (i : Fin m) :
    Fin.firstHalf m (unnormalizedDFT (2 * m) f) i =
      unnormalizedDFT m (Fin.evenPart m f) i +
        cyclicFourierRoot (2 * m) ^ (i : ℕ) * unnormalizedDFT m (Fin.oddPart m f) i := by
  rw [Fin.firstHalf_apply, unnormalizedDFT_apply_sum, Fin.firstHalfIndex_val]
  rw [Fin.sum_univ_two_mul, Finset.sum_add_distrib, unnormalizedDFT_apply_sum,
    unnormalizedDFT_apply_sum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro l _
    simp only [Fin.evenPart, Fin.evenIndex_val]
    have hexp : (i : ℕ) * (2 * (l : ℕ)) = 2 * ((i : ℕ) * (l : ℕ)) := by
      ring
    rw [hexp, pow_mul, cyclicFourierRoot_two_mul_sq]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    simp only [Fin.oddPart, Fin.oddIndex_val]
    have hexp : (i : ℕ) * (2 * (l : ℕ) + 1) = 2 * ((i : ℕ) * (l : ℕ)) + i := by
      ring
    rw [hexp, pow_add, pow_mul, cyclicFourierRoot_two_mul_sq]
    ring

/-- The first half of the length-`2 * m` unnormalized transform is the pointwise sum
of the even-subsequence transform and the Fourier-root-weighted odd-subsequence transform. -/
theorem firstHalf_unnormalizedDFT_eq (m : ℕ) [NeZero m] (f : Fin (2 * m) → ℂ) :
    Fin.firstHalf m (unnormalizedDFT (2 * m) f) =
      fun i ↦
        unnormalizedDFT m (Fin.evenPart m f) i +
          cyclicFourierRoot (2 * m) ^ (i : ℕ) * unnormalizedDFT m (Fin.oddPart m f) i := by
  funext i
  exact firstHalf_unnormalizedDFT_apply m f i

/-- In the second half of the unnormalized transform of a signal of length `2 * m`,
each coordinate subtracts the Fourier-root-weighted odd-subsequence transform from
the even-subsequence transform. -/
theorem secondHalf_unnormalizedDFT_apply (m : ℕ) [NeZero m] (f : Fin (2 * m) → ℂ) (i : Fin m) :
    Fin.secondHalf m (unnormalizedDFT (2 * m) f) i =
      unnormalizedDFT m (Fin.evenPart m f) i -
        cyclicFourierRoot (2 * m) ^ (i : ℕ) * unnormalizedDFT m (Fin.oddPart m f) i := by
  rw [Fin.secondHalf_apply, unnormalizedDFT_apply_sum, Fin.secondHalfIndex_val]
  rw [Fin.sum_univ_two_mul, Finset.sum_add_distrib, unnormalizedDFT_apply_sum,
    unnormalizedDFT_apply_sum, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro l _
    simp only [Fin.evenPart, Fin.evenIndex_val]
    have hexp : (m + (i : ℕ)) * (2 * (l : ℕ)) = 2 * (m * (l : ℕ) + (i : ℕ) * (l : ℕ)) := by
      ring
    rw [hexp, pow_mul, cyclicFourierRoot_two_mul_sq, pow_add, pow_mul, cyclicFourierRoot_pow_card]
    simp
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    simp only [Fin.oddPart, Fin.oddIndex_val]
    have hexp :
        (m + (i : ℕ)) * (2 * (l : ℕ) + 1) =
          2 * (m * (l : ℕ) + (i : ℕ) * (l : ℕ)) + (m + i) := by
      ring
    rw [hexp, pow_add, pow_mul, cyclicFourierRoot_two_mul_sq, pow_add, pow_mul,
      cyclicFourierRoot_pow_card, cyclicFourierRoot_two_mul_half_shift]
    ring

/-- The second half of the length-`2 * m` unnormalized transform is the pointwise difference
of the even-subsequence transform and the Fourier-root-weighted odd-subsequence transform. -/
theorem secondHalf_unnormalizedDFT_eq (m : ℕ) [NeZero m] (f : Fin (2 * m) → ℂ) :
    Fin.secondHalf m (unnormalizedDFT (2 * m) f) =
      fun i ↦
        unnormalizedDFT m (Fin.evenPart m f) i -
          cyclicFourierRoot (2 * m) ^ (i : ℕ) * unnormalizedDFT m (Fin.oddPart m f) i := by
  funext i
  exact secondHalf_unnormalizedDFT_apply m f i


private theorem unnormalizedDFT_finCongr {n m : ℕ} [NeZero n] [NeZero m]
    (h : n = m) (f : Fin n → ℂ) (i : Fin n) :
    unnormalizedDFT n f i =
      unnormalizedDFT m (fun j ↦ f ((finCongr h).symm j)) (finCongr h i) := by
  subst m
  simp

private theorem get_vectorOfFn {n : ℕ} (f : Fin n → ℂ) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  exact congrArg f (Fin.ext rfl)

/-- The forward radix-two FFT on a signal of length `2 ^ k`, with its multiplication tally.
The even and odd subsequences are transformed recursively. Each butterfly tabulates one
weighted odd coordinate and shares it between the sum and the difference. The tally
charges one multiplication per butterfly, including unit twiddles, and excludes computing
the twiddle constants, additions, subtractions, and indexing. -/
noncomputable def radixTwoFFTWithCount :
    (k : ℕ) → (Fin (2 ^ k) → ℂ) → Vector ℂ (2 ^ k) × ℕ
  | 0, f => (Vector.ofFn f, 0)
  | k + 1, f =>
    let m := 2 ^ k
    let e := finCongr (show 2 ^ (k + 1) = 2 * m by rw [pow_succ, Nat.mul_comm])
    let g := fun j ↦ f (e.symm j)
    let even := radixTwoFFTWithCount k (Fin.evenPart m g)
    let odd := radixTwoFFTWithCount k (Fin.oddPart m g)
    let products := Vector.ofFn fun j : Fin m ↦
      cyclicFourierRoot (2 * m) ^ (j : ℕ) * odd.1.get j
    let output := Vector.ofFn fun i : Fin (2 ^ (k + 1)) ↦
      let (b, j) := finProdFinEquiv.symm (e i)
      if b = (0 : Fin 2) then even.1.get j + products.get j
      else even.1.get j - products.get j
    (output, even.2 + odd.2 + products.toArray.size)

/-- At every coordinate, the radix-two FFT output equals the unnormalized forward
discrete Fourier transform of the input signal. -/
theorem radixTwoFFTWithCount_apply (k : ℕ) (f : Fin (2 ^ k) → ℂ) (i : Fin (2 ^ k)) :
    (radixTwoFFTWithCount k f).1.get i = unnormalizedDFT (2 ^ k) f i := by
  induction k with
  | zero =>
    have hi : i = 0 := Fin.eq_zero (i : Fin 1)
    subst i
    simp [radixTwoFFTWithCount, get_vectorOfFn, unnormalizedDFT_apply_sum]
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    let e := finCongr h
    rw [unnormalizedDFT_finCongr h f i]
    obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv.trans e.symm).surjective i
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    rcases hb with rfl | rfl
    · simpa only [radixTwoFFTWithCount, get_vectorOfFn, e, Equiv.trans_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply, ite_true, ih,
        Fin.firstHalf_apply] using
        (firstHalf_unnormalizedDFT_apply (2 ^ k) (fun l ↦ f (e.symm l)) j).symm
    · simpa only [radixTwoFFTWithCount, get_vectorOfFn, e, Equiv.trans_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ih, Fin.secondHalf_apply] using
        (secondHalf_unnormalizedDFT_apply (2 ^ k) (fun l ↦ f (e.symm l)) j).symm

/-- The number of scheduled twiddle multiplications for a radix-two FFT of length
`2 ^ k`, read from the counted transform of the zero signal. -/
noncomputable def radixTwoFFTMultCount (k : ℕ) : ℕ :=
  (radixTwoFFTWithCount k 0).2

/-- Every signal of length `2 ^ k` incurs the same twiddle multiplication tally. -/
theorem radixTwoFFTWithCount_snd (k : ℕ) (f : Fin (2 ^ k) → ℂ) :
    (radixTwoFFTWithCount k f).2 = radixTwoFFTMultCount k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (radixTwoFFTWithCount (k + 1) f).2 = (radixTwoFFTWithCount (k + 1) 0).2
    simp only [radixTwoFFTWithCount, Vector.size_toArray, ih]

/-- A length-one FFT incurs no twiddle multiplications. -/
theorem radixTwoFFTMultCount_zero : radixTwoFFTMultCount 0 = 0 := by
  simp only [radixTwoFFTMultCount, radixTwoFFTWithCount]

/-- A radix-two FFT of length `2 ^ (k + 1)` incurs twice the tally of a half-length
transform, plus one twiddle multiplication for each of its `2 ^ k` butterflies. -/
theorem radixTwoFFTMultCount_succ (k : ℕ) :
    radixTwoFFTMultCount (k + 1) = 2 * radixTwoFFTMultCount k + 2 ^ k := by
  conv_lhs => rw [radixTwoFFTMultCount, radixTwoFFTWithCount]
  simp [radixTwoFFTWithCount_snd, two_mul]

/-- The length-`2 ^ k` radix-two FFT incurs `(2 ^ k * k) / 2` twiddle multiplications. -/
theorem radixTwoFFTMultCount_eq (k : ℕ) : radixTwoFFTMultCount k = (2 ^ k * k) / 2 := by
  have h : 2 * radixTwoFFTMultCount k = 2 ^ k * k := by
    induction k with
    | zero => simp [radixTwoFFTMultCount_zero]
    | succ k ih =>
      rw [radixTwoFFTMultCount_succ, Nat.mul_add, ih, pow_succ]
      ring
  omega

end Matrix
