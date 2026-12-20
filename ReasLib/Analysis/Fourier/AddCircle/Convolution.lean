/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convolution.AddCircle
public import ReasLib.Analysis.Fourier.AddCircle

/-!
# Fourier characters under periodic convolution

Convolution by a continuous complex-valued function on the unit additive circle
acts on each Fourier character by multiplication by the corresponding Fourier
coefficient of the function. On a trigonometric polynomial, the action is given
by applying these multipliers term by term to the finite Fourier sum.

## References

* Terence Tao, *Analysis II*, Section 5.4.
-/

public section

namespace ContinuousMap

/-- Each Fourier character is an eigenfunction for periodic convolution by a continuous map,
with eigenvalue the corresponding Fourier coefficient of that map. -/
lemma periodicConvolution_fourier
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    periodicConvolution f (fourier (T := (1 : ℝ)) n) = (fourierCoeff f n) • fourier (T := (1 : ℝ)) n := by
  ext x
  rw [periodicConvolution_apply, ContinuousMap.smul_apply, smul_eq_mul]
  calc
    (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * fourier (T := (1 : ℝ)) n (x - (y : AddCircle (1 : ℝ))))
      = ∫ y in Set.Icc (0 : ℝ) 1,
          fourier (T := (1 : ℝ)) n x *
            (f (y : AddCircle (1 : ℝ)) * fourier (T := (1 : ℝ)) (-n) (y : AddCircle (1 : ℝ))) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with y
            rw [AddCircle.fourier_sub_apply n x (y : AddCircle (1 : ℝ))]
            ring
    _ = fourier (T := (1 : ℝ)) n x *
          (∫ y in Set.Icc (0 : ℝ) 1,
            f (y : AddCircle (1 : ℝ)) * fourier (T := (1 : ℝ)) (-n) (y : AddCircle (1 : ℝ))) := by
            rw [MeasureTheory.integral_const_mul]
    _ = fourier (T := (1 : ℝ)) n x * (fourierCoeff f n) := by
          rw [integral_Icc_mul_fourier_neg_eq_fourierCoeff f n]
    _ = fourierCoeff f n * fourier (T := (1 : ℝ)) n x := by
          ring

/-- Periodic convolution acts on a symmetric finite Fourier sum by multiplying each coefficient
by the corresponding Fourier coefficient of the left factor. -/
lemma periodicConvolution_fourier_sum
    (f : C(AddCircle (1 : ℝ), ℂ)) (N : ℕ) (c : ℤ → ℂ) :
    periodicConvolution f
      (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => c k • fourier (T := (1 : ℝ)) k))
      =
    Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k => (fourierCoeff f k * c k) • fourier (T := (1 : ℝ)) k) := by
  classical
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  change periodicConvolution f (Finset.sum s (fun k => c k • fourier (T := (1 : ℝ)) k)) =
    Finset.sum s (fun k => (fourierCoeff f k * c k) • fourier (T := (1 : ℝ)) k)
  refine Finset.induction_on s ?_ ?_
  · ext x
    simp [periodicConvolution_apply]
  · intro a t ha ht
    have hAdd := (periodicConvolution_bilinearity f (c a • fourier (T := (1 : ℝ)) a)
      (Finset.sum t (fun k => c k • fourier (T := (1 : ℝ)) k)) (1 : ℂ)).1
    simp only [Finset.sum_insert ha, hAdd, ht]
    have hHead :
        periodicConvolution f (c a • fourier (T := (1 : ℝ)) a) =
          (fourierCoeff f a * c a) • fourier (T := (1 : ℝ)) a := by
      calc
      periodicConvolution f (c a • fourier (T := (1 : ℝ)) a)
          = c a • periodicConvolution f (fourier (T := (1 : ℝ)) a) :=
              periodicConvolution_smul_right f (fourier (T := (1 : ℝ)) a) (c a)
      _ = c a • ((fourierCoeff f a) • fourier (T := (1 : ℝ)) a) := by
            rw [periodicConvolution_fourier f a]
      _ = (fourierCoeff f a * c a) • fourier (T := (1 : ℝ)) a := by
            simp [smul_smul, mul_comm]
    exact congrArg (fun u => u + Finset.sum t (fun k => (fourierCoeff f k * c k) • fourier (T := (1 : ℝ)) k))
      hHead

/-- Periodic convolution acts diagonally on Fourier characters and symmetric finite Fourier sums.
Its output on a symmetric finite Fourier sum is a trigonometric polynomial. -/
lemma periodicConvolution_fourier_and_trigSum
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    periodicConvolution f (fourier (T := (1 : ℝ)) n) = (fourierCoeff f n) • fourier (T := (1 : ℝ)) n ∧
    periodicConvolution f
      (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => c k • fourier (T := (1 : ℝ)) k))
      =
    Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k => (fourierCoeff f k * c k) • fourier (T := (1 : ℝ)) k) ∧
    IsTrigonometricPolynomial
      (periodicConvolution f
        (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => c k • fourier (T := (1 : ℝ)) k))) := by
  constructor
  · exact periodicConvolution_fourier f n
  constructor
  · exact periodicConvolution_fourier_sum f N c
  · refine ⟨N, fun k => fourierCoeff f k * c k, ?_⟩
    exact periodicConvolution_fourier_sum f N c

end ContinuousMap

end
