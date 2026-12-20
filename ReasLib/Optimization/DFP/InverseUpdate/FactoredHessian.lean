/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.Defs
public import ReasLib.Optimization.DFP.InverseUpdate.OrthogonalTransport
public import ReasLib.Optimization.DFP.InverseUpdate.Scaling

/-!
# Factored DFP Hessian updates

The direct Hessian update sandwiches the current matrix between two secant
projection factors and adds a rank-one term in the gradient-difference direction.
If the initial Hessian and inverse-Hessian matrices are mutual inverses and both
curvature denominators are nonzero, inverting the factored update gives the
inverse DFP formula. The update is invariant under common nonzero rescaling of the
secant pair and commutes with orthogonal changes of coordinates.
-/

noncomputable section
open scoped Matrix

public section

namespace DFP.InverseUpdate

/-- the factored Hessian rank update
whose inverse is the inverse-form DFP update. -/
def factoredHessianStep {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (s y : n → ℝ) : Matrix n n ℝ :=
  (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec y s) * Z *
    (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec s y) +
      (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec y y

/-- the small public interface of the
factored Hessian rank update. -/
theorem factoredHessianStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (s y : n → ℝ) :
    factoredHessianStep Z s y =
      (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec y s) * Z *
        (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec s y) +
          (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec y y := by
  rfl

/-- removing the secant projection from
DFP leaves exactly its metric rank correction. -/
theorem inverseDFPUpdate_remove_secant {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (s y : n → ℝ)
    (hq : y ⬝ᵥ (H *ᵥ y) ≠ 0) (hr : s ⬝ᵥ y ≠ 0) :
    Matrix.inverseDFPUpdate H s y * (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec y s) =
      H - (y ⬝ᵥ (H *ᵥ y))⁻¹ • Matrix.vecMulVec (H *ᵥ y) (y ᵥ* H) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec,
    Matrix.inverseDFPUpdate_mulVec_secant hq hr, Matrix.inverseDFPUpdate_def]
  abel

/-- complementary rank projections
cancel using only the nonzero secant pairing. -/
theorem complementaryProjection_product {n : Type*} [Fintype n] [DecidableEq n]
    (s y h : n → ℝ) (q : ℝ) (hr : s ⬝ᵥ y ≠ 0) :
    (1 - q • Matrix.vecMulVec h y) *
        (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec s y) +
      (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec s y = 1 := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, dotProduct_comm y s]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- the inverse of the source factored
Hessian update is exactly DFP, obtained from the canonical secant identity. -/
theorem factoredHessianStep_inv {n : Type*} [Fintype n] [DecidableEq n]
    (Z H : Matrix n n ℝ) (s y : n → ℝ) (hHZ : H * Z = 1)
    (hq : y ⬝ᵥ (H *ᵥ y) ≠ 0) (hr : s ⬝ᵥ y ≠ 0) :
    (factoredHessianStep Z s y)⁻¹ = Matrix.inverseDFPUpdate H s y := by
  have hrow : (y ᵥ* H) ᵥ* Z = y := by
    rw [Matrix.vecMul_vecMul, hHZ, Matrix.vecMul_one]
  have hmetric :
      (H - (y ⬝ᵥ (H *ᵥ y))⁻¹ • Matrix.vecMulVec (H *ᵥ y) (y ᵥ* H)) * Z =
        1 - (y ⬝ᵥ (H *ᵥ y))⁻¹ • Matrix.vecMulVec (H *ᵥ y) y := by
    rw [Matrix.sub_mul, hHZ, Matrix.smul_mul, Matrix.vecMulVec_mul, hrow]
  apply Matrix.inv_eq_left_inv
  rw [factoredHessianStep_def, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, inverseDFPUpdate_remove_secant H s y hq hr, hmetric,
    Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.inverseDFPUpdate_mulVec_secant hq hr]
  exact complementaryProjection_product s y (H *ᵥ y) (y ⬝ᵥ (H *ᵥ y))⁻¹ hr

/-- a common nonzero scale cancels in a
secant-normalized rank-one term, including zero-curvature junk values. -/
theorem secantRankTerm_smul {n : Type*} [Fintype n]
    (s y v w : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ((c • s) ⬝ᵥ (c • y))⁻¹ • Matrix.vecMulVec (c • v) (c • w) =
      (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec v w := by
  rw [Matrix.inverseDFPUpdate_secant_denominator_smul]
  by_cases hr : s ⬝ᵥ y = 0
  · simp [hr]
  · ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- the common chord/secant factor cancels
in the original factored Hessian update. -/
theorem factoredHessianStep_smul_pair {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (s y : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    factoredHessianStep Z (c • s) (c • y) = factoredHessianStep Z s y := by
  rw [factoredHessianStep_def, factoredHessianStep_def,
    secantRankTerm_smul s y y s hc, secantRankTerm_smul s y s y hc,
    secantRankTerm_smul s y y y hc]

/-- rotations transport a mixed outer
product by the same coordinate change on both vectors. -/
theorem conjugate_outer {n : Type*} [Fintype n]
    (R : Matrix n n ℝ) (v w : n → ℝ) :
    R * Matrix.vecMulVec v w * R.transpose =
      Matrix.vecMulVec (R *ᵥ v) (R *ᵥ w) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- the factored Hessian update commutes
with an orthogonal change of coordinates. -/
theorem factoredHessianStep_conjugate {n : Type*} [Fintype n] [DecidableEq n]
    (R Z : Matrix n n ℝ) (s y : n → ℝ)
    (hR : R ∈ Matrix.orthogonalGroup n ℝ) :
    R * factoredHessianStep Z s y * R.transpose =
      factoredHessianStep (R * Z * R.transpose) (R *ᵥ s) (R *ᵥ y) := by
  have hRRT := (Matrix.mem_orthogonalGroup_iff _ _).mp hR
  have hRTR := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  have houter (v w : n → ℝ) :
      Matrix.vecMulVec (R *ᵥ v) (R *ᵥ w) =
        R * Matrix.vecMulVec v w * R.transpose := (conjugate_outer R v w).symm
  have hfactor (v w : n → ℝ) :
      1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec (R *ᵥ v) (R *ᵥ w) =
        R * (1 - (s ⬝ᵥ y)⁻¹ • Matrix.vecMulVec v w) * R.transpose := by
    rw [houter]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hRRT]
  rw [factoredHessianStep_def, factoredHessianStep_def,
    Matrix.dotProduct_mulVec_eq_of_mem_orthogonalGroup R hR s y, hfactor, hfactor, houter]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose R, hRTR,
    Matrix.one_mul]

/-- For symmetric mutual inverses `S` and `T`, the factored Hessian update
commutes with congruence by `S` when the displacement is transported by `T`
and the gradient change by `S`. -/
theorem factoredHessianStep_congr_symm {n : Type*} [Fintype n] [DecidableEq n]
    (S T X : Matrix n n ℝ) (v w : n → ℝ)
    (hST : S * T = 1) (hTS : T * S = 1)
    (hS : S.transpose = S) (hT : T.transpose = T) :
    factoredHessianStep (S * X * S) (T *ᵥ v) (S *ᵥ w) =
      S * factoredHessianStep X v w * S := by
  have hpair : (T *ᵥ v) ⬝ᵥ (S *ᵥ w) = v ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hT, hTS, Matrix.vecMul_one]
  -- Transport each rank-one term through the two matrix actions.
  have hwv :
      Matrix.vecMulVec (S *ᵥ w) (T *ᵥ v) =
        S * Matrix.vecMulVec w v * T := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [← Matrix.vecMul_transpose T v, hT]
  have hvw :
      Matrix.vecMulVec (T *ᵥ v) (S *ᵥ w) =
        T * Matrix.vecMulVec v w * S := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [← Matrix.vecMul_transpose S w, hS]
  have hww :
      Matrix.vecMulVec (S *ᵥ w) (S *ᵥ w) =
        S * Matrix.vecMulVec w w * S := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [← Matrix.vecMul_transpose S w, hS]
  -- Factor each transformed rank-one correction before cancelling S and T.
  have hfactor (A : Matrix n n ℝ) :
      1 - (v ⬝ᵥ w)⁻¹ • (S * A * T) =
        S * (1 - (v ⬝ᵥ w)⁻¹ • A) * T := by
    calc
      1 - (v ⬝ᵥ w)⁻¹ • (S * A * T) =
          S * T - (v ⬝ᵥ w)⁻¹ • (S * A * T) := by rw [hST]
      _ = S * (1 - (v ⬝ᵥ w)⁻¹ • A) * T := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one]
  have hfactor' (A : Matrix n n ℝ) :
      1 - (v ⬝ᵥ w)⁻¹ • (T * A * S) =
        T * (1 - (v ⬝ᵥ w)⁻¹ • A) * S := by
    calc
      1 - (v ⬝ᵥ w)⁻¹ • (T * A * S) =
          T * S - (v ⬝ᵥ w)⁻¹ • (T * A * S) := by rw [hTS]
      _ = T * (1 - (v ⬝ᵥ w)⁻¹ • A) * S := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one]
  rw [factoredHessianStep_def, factoredHessianStep_def, hpair,
    hwv, hvw, hww, hfactor, hfactor']
  simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, hTS, hST, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.smul_mul]

/-- inversion commutes with orthogonal
conjugation, including the canonical inverse at singular matrices. -/
theorem conjugate_inv {n : Type*} [Fintype n] [DecidableEq n]
    (R Z : Matrix n n ℝ) (hR : R ∈ Matrix.orthogonalGroup n ℝ) :
    (R * Z * R.transpose)⁻¹ = R * Z⁻¹ * R.transpose := by
  have hRinv : R⁻¹ = R.transpose :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff _ _).mp hR)
  have hRTinv : R.transpose⁻¹ = R :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hRTinv, hRinv, Matrix.mul_assoc]

/-- multiplication of conjugated matrices
cancels the intermediate orthogonal frame. -/
theorem conjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    (R A B : Matrix n n ℝ) (hR : R ∈ Matrix.orthogonalGroup n ℝ) :
    (R * A * R.transpose) * (R * B * R.transpose) = R * (A * B) * R.transpose := by
  have hRTR := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose R, hRTR, Matrix.one_mul]

/-- rotating a positive definite matrix
preserves positive definiteness. -/
theorem conjugate_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (R Z : Matrix n n ℝ) (hR : R ∈ Matrix.orthogonalGroup n ℝ) (hZ : Z.PosDef) :
    (R * Z * R.transpose).PosDef := by
  have hRRT := (Matrix.mem_orthogonalGroup_iff _ _).mp hR
  have hinjective : Function.Injective R.transpose.mulVec := by
    intro x y hxy
    have h := congrArg R.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hRRT, Matrix.one_mulVec] using h
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hZ.conjTranspose_mul_mul_same hinjective

end DFP.InverseUpdate
