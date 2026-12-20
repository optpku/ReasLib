/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.PeriodicL2
import ReasLib.Analysis.Fourier.AddCircle

/-!
# Fourier modes of continuous periodic functions

The functions `x ↦ exp(2πinx)` for integer `n` are one-periodic, have pointwise
norm one, and are orthonormal under the periodic `L²` inner product.

`sumModes N` adds the first `N` positive-frequency modes. Its squared `L²` norm
is `N`, while its value at zero is `N` and its pointwise norm is at most `N`.
`averageModes N` scales this sum by the reciprocal of `N`.

## References

* Terence Tao, *Analysis II*, Section 5.2.
-/

@[expose] public section

namespace PeriodicModes

/-- The integer Fourier mode at frequency `n` is the continuous one-periodic function
`x ↦ exp(2πinx)`. -/
noncomputable def mode
    (n : ℤ) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨fun x : ℝ => Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)),
    by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        AddCircle.continuous_periodic_fourier_exp n⟩

/-- The value of the integer Fourier mode at a real point is its exponential phase. -/
lemma mode_apply (n : ℤ) (x : ℝ) :
    (mode n).1 x = Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)) :=
  rfl

/-- Every Fourier mode has unit pointwise magnitude. -/
lemma norm_mode_apply
    (n : ℤ) (x : ℝ) :
    ‖(mode n).1 x‖ = 1 := by
  change ‖Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))‖ = 1
  have hRewrite :
      (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))
        = (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    simp [mul_comm, mul_left_comm]
  rw [hRewrite]
  simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (n : ℝ) * x)

/-- Fourier modes have orthonormal inner products on `[0,1]`. -/
lemma inner_mode_mode
    (m n : ℤ) :
    periodicInnerProduct (mode m) (mode n) =
      if m = n then (1 : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    unfold periodicInnerProduct
    have hInt :
        (∫ x in Set.Icc (0 : ℝ) 1,
          (mode m).1 x * star ((mode m).1 x))
          = ∫ x in Set.Icc (0 : ℝ) 1, (1 : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      have hNorm : ‖Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))‖ = 1 :=
        norm_mode_apply m x
      have hMulConj :
          Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)) *
              star (Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) = (1 : ℂ) := by
        calc
          Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)) *
              star (Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)))
              = (((Complex.normSq
                    (Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) : ℝ)) : ℂ) := by
                  simpa using
                    (Complex.mul_conj (Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))))
          _ = ((‖Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
                simp [Complex.normSq_eq_norm_sq]
          _ = (1 : ℂ) := by simp [hNorm]
      simpa [mode] using hMulConj
    rw [hInt]
    simp
  · have hDiff : (m - n : ℤ) ≠ 0 := sub_ne_zero.mpr hmn
    have hIntRewrite :
        (∫ x in Set.Icc (0 : ℝ) 1,
          (mode m).1 x * star ((mode n).1 x))
          = ∫ x in Set.Icc (0 : ℝ) 1,
              Complex.exp (((((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      change
        Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)) *
            star (Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) =
          Complex.exp (((((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)))
      set z : ℂ := (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))
      have hStarExp : star (Complex.exp z) = Complex.exp (star z) := by
        simpa using (Complex.exp_conj z).symm
      have hz : star z = (-((n : ℂ) * (2 * Real.pi * Complex.I))) * (x : ℂ) := by
        simp [z, mul_comm]
      rw [show star (Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) =
            star (Complex.exp z) by simp [z]]
      rw [hStarExp, hz]
      rw [← Complex.exp_add]
      have hArg :
          (((m : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)) +
              ((-((n : ℂ) * (2 * Real.pi * Complex.I))) * (x : ℂ))
            = (((((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) := by
        simp [sub_eq_add_neg, mul_add, add_mul, mul_comm, mul_left_comm]
      rw [hArg]
    unfold periodicInnerProduct
    rw [hIntRewrite]
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    have hCoeffNe : ((((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.two_pi_I_ne_zero
      exact_mod_cast hDiff
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le
      (f := fun x : ℝ => Complex.exp (((((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))))
      h01]
    rw [integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := (((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) hCoeffNe]
    have hExpCoeff :
        Complex.exp ((((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I (m - n)
    simp only [ite_eq_right hmn, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero, hExpCoeff, sub_self, zero_div]

/-- Every Fourier mode has `L^2` norm squared equal to `1`. -/
lemma l2_sq_mode
    (n : ℤ) :
    periodicL2Norm (mode n) ^ (2 : ℕ) = (1 : ℝ) := by
  calc
    periodicL2Norm (mode n) ^ (2 : ℕ)
        = (periodicInnerProduct (mode n) (mode n)).re :=
          (periodicInnerProduct_re_self_eq_sq_l2Norm (mode n)).symm
    _ = (if n = n then (1 : ℂ) else 0).re := by
          rw [inner_mode_mode]
    _ = (1 : ℝ) := by simp

/-- Partial sums of positive Fourier modes. -/
noncomputable def sumModes : ℕ → {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}
  | 0 => smulPeriodicFunction (0 : ℂ) (mode 0)
  | N + 1 => addPeriodicFunction (sumModes N) (mode (N + 1))

/-- The sum with no positive frequencies is the zero scalar multiple of the constant mode. -/
lemma sumModes_zero : sumModes 0 = smulPeriodicFunction (0 : ℂ) (mode 0) := rfl

/-- The successor partial sum adds the next positive frequency. -/
lemma sumModes_succ (N : ℕ) :
    sumModes (N + 1) = addPeriodicFunction (sumModes N) (mode (N + 1)) := rfl

/-- `sumModes N` is orthogonal to any higher mode. -/
lemma inner_sumModes_mode_of_lt
    (N k : ℕ) (hk : N < k) :
    periodicInnerProduct (sumModes N) (mode k) = 0 := by
  induction N generalizing k with
  | zero =>
      calc
        periodicInnerProduct (sumModes 0) (mode k)
            = periodicInnerProduct
                (smulPeriodicFunction (0 : ℂ) (mode 0))
                (mode k) := rfl
        _ = (0 : ℂ) * periodicInnerProduct (mode 0) (mode k) := by
              exact PeriodicL2.inner_smul_left 0 (mode 0) (mode k)
        _ = 0 := by simp
  | succ n ih =>
      have hnk : n < k := lt_trans (Nat.lt_succ_self n) hk
      have hNe : ((n + 1 : ℤ) ≠ (k : ℤ)) := by
        exact_mod_cast (Nat.ne_of_lt hk)
      have hMode :
          periodicInnerProduct (mode (n + 1))
            (mode k) = 0 := by
        rw [inner_mode_mode, ite_eq_right hNe]
      calc
        periodicInnerProduct (sumModes (n + 1)) (mode k)
            = periodicInnerProduct
                (addPeriodicFunction (sumModes n) (mode (n + 1)))
                (mode k) := rfl
        _ = periodicInnerProduct (sumModes n) (mode k) +
              periodicInnerProduct (mode (n + 1))
                (mode k) := by
              exact PeriodicL2.inner_add_left (sumModes n) (mode (n + 1)) (mode k)
        _ = 0 := by simpa [ih k hnk, hMode]

/-- `sumModes N` is orthogonal to the next mode. -/
private lemma inner_sumModes_next
    (N : ℕ) :
    periodicInnerProduct (sumModes N) (mode (N + 1)) = 0 := by
  exact inner_sumModes_mode_of_lt N (N + 1) (Nat.lt_succ_self N)

/-- Constant mode is orthogonal to `sumModes N`. -/
lemma inner_mode_zero_sumModes
    (N : ℕ) :
    periodicInnerProduct (mode 0) (sumModes N) = 0 := by
  induction N with
  | zero =>
      calc
        periodicInnerProduct (mode 0) (sumModes 0)
            = periodicInnerProduct (mode 0)
                (smulPeriodicFunction (0 : ℂ) (mode 0)) := rfl
        _ = star (0 : ℂ) * periodicInnerProduct (mode 0) (mode 0) := by
              exact PeriodicL2.inner_smul_right 0 (mode 0) (mode 0)
        _ = 0 := by simp
  | succ n ih =>
      have hNe : (0 : ℤ) ≠ (n + 1 : ℤ) := by
        exact_mod_cast (Nat.succ_ne_zero n)
      have hMode :
          periodicInnerProduct (mode 0)
            (mode (n + 1)) = 0 := by
        rw [inner_mode_mode, ite_eq_right hNe]
      calc
        periodicInnerProduct (mode 0) (sumModes (n + 1))
            = periodicInnerProduct (mode 0)
                (addPeriodicFunction (sumModes n) (mode (n + 1))) := rfl
        _ = periodicInnerProduct (mode 0) (sumModes n) +
              periodicInnerProduct (mode 0)
                (mode (n + 1)) := by
              exact PeriodicL2.inner_add_right (mode 0) (sumModes n) (mode (n + 1))
        _ = 0 := by simpa [ih, hMode]

/-- `sumModes N` has exact `L^2` norm square `N`. -/
lemma l2_sq_sumModes
    (N : ℕ) :
    periodicL2Norm (sumModes N) ^ (2 : ℕ) = (N : ℝ) := by
  induction N with
  | zero =>
      calc
        periodicL2Norm (sumModes 0) ^ (2 : ℕ)
            = periodicL2Norm (smulPeriodicFunction (0 : ℂ) (mode 0)) ^ (2 : ℕ) := rfl
        _ = ((‖(0 : ℂ)‖ * periodicL2Norm (mode 0)) : ℝ) ^ (2 : ℕ) := by
              rw [periodicL2Norm_smul]
        _ = ((0 : ℕ) : ℝ) := by norm_num
  | succ n ih =>
      have hOrth :
          periodicInnerProduct (sumModes n) (mode (n + 1)) = 0 :=
        inner_sumModes_next n
      have hPyth :=
        periodicL2Norm_pythagoras (sumModes n) (mode (n + 1)) hOrth
      calc
        periodicL2Norm (sumModes (n + 1)) ^ (2 : ℕ)
            = periodicL2Norm
                (addPeriodicFunction (sumModes n) (mode (n + 1))) ^ (2 : ℕ) := rfl
        _ = periodicL2Norm (sumModes n) ^ (2 : ℕ) +
              periodicL2Norm (mode (n + 1)) ^ (2 : ℕ) := hPyth
        _ = (n : ℝ) + 1 := by
              rw [ih, l2_sq_mode]
        _ = ((n + 1 : ℕ) : ℝ) := by norm_num

/-- Value of `sumModes N` at `0` is exactly `N`. -/
lemma sumModes_apply_zero
    (N : ℕ) :
    (sumModes N).1 (0 : ℝ) = (N : ℂ) := by
  induction N with
  | zero =>
      simp [sumModes, smulPeriodicFunction]
  | succ n ih =>
      calc
        (sumModes (n + 1)).1 (0 : ℝ)
            = (sumModes n).1 0 + (mode (n + 1)).1 0 := by
              simp [sumModes, addPeriodicFunction]
        _ = (n : ℂ) + 1 := by
              rw [ih]
              simp [mode]
        _ = ((n + 1 : ℕ) : ℂ) := by norm_num

/-- The first `N` positive Fourier modes sum to a function of magnitude at most `N`
at every real point. -/
lemma norm_sumModes_apply_le
    (N : ℕ) (x : ℝ) :
    ‖(sumModes N).1 x‖ ≤ (N : ℝ) := by
  induction N with
  | zero =>
      simp [sumModes, smulPeriodicFunction]
  | succ n ih =>
      calc
        ‖(sumModes (n + 1)).1 x‖
            = ‖(sumModes n).1 x + (mode (n + 1)).1 x‖ := by
                simp [sumModes, addPeriodicFunction]
        _ ≤ ‖(sumModes n).1 x‖ + ‖(mode (n + 1)).1 x‖ := norm_add_le _ _
        _ = ‖(sumModes n).1 x‖ + 1 := by
              rw [norm_mode_apply]
        _ ≤ (n : ℝ) + 1 := by linarith [ih]
        _ = ((n + 1 : ℕ) : ℝ) := by norm_num

/-- Normalized average of the first `N` positive Fourier modes. -/
noncomputable def averageModes
    (N : ℕ) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  smulPeriodicFunction ((1 / (N : ℝ)) : ℂ) (sumModes N)

/-- The average is the partial sum scaled by the complex cast of the real reciprocal. -/
lemma averageModes_eq_smul (N : ℕ) :
    averageModes N = smulPeriodicFunction ((1 / (N : ℝ)) : ℂ) (sumModes N) := rfl

end PeriodicModes
