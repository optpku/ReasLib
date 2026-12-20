/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import ReasLib.LinearAlgebra.Matrix.Normal
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.NoncommRing

/-!
# Hermitian parts of complex matrices

The Hermitian real and imaginary parts recover a complex matrix. For a normal matrix,
their Euclidean linear maps commute and have an internal direct sum of joint eigenspaces.
-/

public section

namespace MatDecompFormal.Instances

open Matrix

variable {ι : Type*}

/-- The Hermitian real part of a complex square matrix is half its sum with its adjoint. -/
@[expose] noncomputable def normalHermitianPart [Fintype ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (A + Aᴴ)

/-- The adjoint average is the underlying matrix of the self-adjoint real part. -/
theorem normalHermitianPart_eq_realPart [Fintype ι] (A : Matrix ι ι ℂ) :
    normalHermitianPart A = (realPart A : Matrix ι ι ℂ) := by
  rw [normalHermitianPart, realPart_apply_coe, ← Complex.coe_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, Matrix.star_eq_conjTranspose]

/-- The adjoint average of a complex square matrix is Hermitian. -/
lemma normalHermitianPart_isHermitian [Fintype ι] (A : Matrix ι ι ℂ) :
    (normalHermitianPart A).IsHermitian := by
  rw [Matrix.IsHermitian, normalHermitianPart]
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

/--
The Hermitian imaginary part of a complex square matrix is minus half the imaginary unit
times its difference from its adjoint.
-/
@[expose] noncomputable def normalImagHermitianPart [Fintype ι] (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (-(Complex.I) * (2 : ℂ)⁻¹) • (A - Aᴴ)

/-- The scaled adjoint difference is the underlying matrix of the self-adjoint imaginary part. -/
theorem normalImagHermitianPart_eq_imaginaryPart [Fintype ι] (A : Matrix ι ι ℂ) :
    normalImagHermitianPart A = (imaginaryPart A : Matrix ι ι ℂ) := by
  rw [normalImagHermitianPart, imaginaryPart_apply_coe, ← Complex.coe_smul, smul_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, Matrix.star_eq_conjTranspose]

/-- The scaled adjoint difference of a complex square matrix is Hermitian. -/
lemma normalImagHermitianPart_isHermitian [Fintype ι] (A : Matrix ι ι ℂ) :
    (normalImagHermitianPart A).IsHermitian := by
  rw [Matrix.IsHermitian, normalImagHermitianPart]
  ext i j
  simp [sub_eq_add_neg, Complex.conj_I]
  ring_nf

/-- A complex matrix is its Hermitian real part plus `Complex.I` times its Hermitian imaginary part. -/
lemma normalHermitian_imag_recombine [Fintype ι] (A : Matrix ι ι ℂ) :
    A = normalHermitianPart A + Complex.I • normalImagHermitianPart A := by
  rw [normalHermitianPart, normalImagHermitianPart]
  ext i j
  simp [sub_eq_add_neg, ← mul_assoc, Complex.I_mul_I]
  ring_nf

private lemma normalHermitian_imag_raw_commute [Fintype ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    (A + Aᴴ) * (A - Aᴴ) = (A - Aᴴ) * (A + Aᴴ) := by
  calc
    (A + Aᴴ) * (A - Aᴴ) =
        A * A - A * Aᴴ + (Aᴴ * A - Aᴴ * Aᴴ) := by
      noncomm_ring
    _ = A * A - Aᴴ * Aᴴ := by
      rw [hA]
      noncomm_ring
    _ = A * A - Aᴴ * A + (A * Aᴴ - Aᴴ * Aᴴ) := by
      rw [hA]
      noncomm_ring
    _ = (A - Aᴴ) * (A + Aᴴ) := by
      noncomm_ring

/-- The Hermitian real and imaginary parts of a normal matrix commute. -/
lemma normalHermitian_imag_commute [Fintype ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    normalHermitianPart A * normalImagHermitianPart A =
      normalImagHermitianPart A * normalHermitianPart A := by
  rw [normalHermitianPart, normalImagHermitianPart]
  calc
    ((2 : ℂ)⁻¹ • (A + Aᴴ)) * ((-Complex.I * (2 : ℂ)⁻¹) • (A - Aᴴ))
        = (((2 : ℂ)⁻¹ * (-Complex.I * (2 : ℂ)⁻¹)) • ((A + Aᴴ) * (A - Aᴴ))) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      simp [smul_eq_mul]
      ring_nf
    _ = (((-Complex.I * (2 : ℂ)⁻¹) * (2 : ℂ)⁻¹) • ((A - Aᴴ) * (A + Aᴴ))) := by
      rw [normalHermitian_imag_raw_commute A hA]
      congr 1
      ring
    _ = ((-Complex.I * (2 : ℂ)⁻¹) • (A - Aᴴ)) * ((2 : ℂ)⁻¹ • (A + Aᴴ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      simp [smul_eq_mul]
      ring_nf

/-- The Euclidean linear map of the Hermitian real part is symmetric. -/
lemma normalHermitianPart_isSymmetric [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (normalHermitianPart A).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (normalHermitianPart_isHermitian A)

/-- The Euclidean linear map of the Hermitian imaginary part is symmetric. -/
lemma normalImagHermitianPart_isSymmetric [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (normalImagHermitianPart A).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (normalImagHermitianPart_isHermitian A)

/-- The Euclidean linear maps of the two Hermitian parts of a normal matrix commute. -/
lemma normalHermitian_imag_toEuclideanLin_commute [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    Commute (Matrix.toEuclideanLin (normalHermitianPart A))
      (Matrix.toEuclideanLin (normalImagHermitianPart A)) := by
  rw [Commute, SemiconjBy]
  simp only [Module.End.mul_eq_comp]
  change Matrix.toLpLin 2 2 (normalHermitianPart A) ∘ₗ
      Matrix.toLpLin 2 2 (normalImagHermitianPart A) =
    Matrix.toLpLin 2 2 (normalImagHermitianPart A) ∘ₗ
      Matrix.toLpLin 2 2 (normalHermitianPart A)
  rw [← Matrix.toLpLin_mul_same 2, ← Matrix.toLpLin_mul_same 2,
    normalHermitian_imag_commute A hA]

/--
The joint eigenspaces of the two Hermitian parts of a normal matrix form an internal direct sum.
The second coordinate is the real-part eigenvalue and the first is the imaginary-part eigenvalue.
-/
lemma normalHermitianPart_joint_eigenspaces_internal [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    DirectSum.IsInternal
      (fun p : ℂ × ℂ =>
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A)) p.2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A)) p.1)) := by
  exact LinearMap.IsSymmetric.directSum_isInternal_of_commute
    (normalHermitianPart_isSymmetric A)
    (normalImagHermitianPart_isSymmetric A)
    (normalHermitian_imag_toEuclideanLin_commute A hA)

end MatDecompFormal.Instances
