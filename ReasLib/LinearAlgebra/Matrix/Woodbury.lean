/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Woodbury identities for matrix updates

For an invertible matrix `A` and rectangular factors `U` and `V`,
the update `A + U * V` is invertible exactly when
`1 + V * A⁻¹ * U` is invertible. The rank-one specialization gives
the Sherman–Morrison inverse formula. Over a field, its denominator
is the scalar `1 + v ⬝ᵥ (A⁻¹ *ᵥ u)` for the outer product of
`u` and `v`.

The module also uses the Woodbury identity to prove that the covariance
and precision formulas for the gain of a real observation matrix agree
under the stated invertibility assumptions.
-/

public section

open scoped Matrix

namespace Matrix

universe u v

/-- The Sherman–Morrison formula gives the inverse of the rank-one update `A + U * V`
when `A` and `1 + V * A⁻¹ * U` are units. This is the Woodbury identity with update
index `Fin 1` and middle matrix equal to the identity. -/
theorem shermanMorrison
    {n : Type u} [Fintype n] [DecidableEq n] {α : Type v} [CommRing α]
    (A : Matrix n n α) (U : Matrix n (Fin 1) α) (V : Matrix (Fin 1) n α)
    (hA : IsUnit A)
    (hRankOne : IsUnit ((1 : Matrix (Fin 1) (Fin 1) α) + V * A⁻¹ * U)) :
    (A + U * V)⁻¹ =
      A⁻¹ - A⁻¹ * U * ((1 : Matrix (Fin 1) (Fin 1) α) + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  have hRankOne' : IsUnit ((1 : Matrix (Fin 1) (Fin 1) α)⁻¹ + V * A⁻¹ * U) := by
    simpa using hRankOne
  simpa using
    Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin 1) (Fin 1) α) V hA isUnit_one hRankOne'

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- The covariance-form gain `ΓXX * Kᵀ * (K * ΓXX * Kᵀ + C_N)⁻¹` equals the
precision-form gain `(Kᵀ * C_N⁻¹ * K + ΓXX⁻¹)⁻¹ * Kᵀ * C_N⁻¹` when the covariance
matrices `ΓXX` and `C_N` and the precision sum `Kᵀ * C_N⁻¹ * K + ΓXX⁻¹` are units. -/
theorem covarianceGain_eq_precisionGain
    (K : Matrix m n ℝ) (ΓXX : Matrix n n ℝ) (C_N : Matrix m m ℝ)
    (hΓXX : IsUnit ΓXX) (hC_N : IsUnit C_N)
    (h_precision : IsUnit (Kᵀ * C_N⁻¹ * K + ΓXX⁻¹)) :
    ΓXX * Kᵀ * (K * ΓXX * Kᵀ + C_N)⁻¹ =
      (Kᵀ * C_N⁻¹ * K + ΓXX⁻¹)⁻¹ * Kᵀ * C_N⁻¹ := by
  let G : Matrix n m ℝ := Kᵀ * C_N⁻¹
  let P : Matrix n n ℝ := Kᵀ * C_N⁻¹ * K + ΓXX⁻¹
  have hΓXX_det := (Matrix.isUnit_iff_isUnit_det ΓXX).mp hΓXX
  have hP_det := (Matrix.isUnit_iff_isUnit_det P).mp h_precision
  have h_precision' : IsUnit (ΓXX⁻¹ + Kᵀ * C_N⁻¹ * K) := by
    simpa only [add_comm ΓXX⁻¹] using h_precision
  have h_woodbury :
      (C_N + K * ΓXX * Kᵀ)⁻¹ =
        C_N⁻¹ - C_N⁻¹ * K * P⁻¹ * Kᵀ * C_N⁻¹ := by
    simpa only [P, add_comm ΓXX⁻¹] using
      Matrix.add_mul_mul_inv_eq_sub C_N K ΓXX Kᵀ hC_N hΓXX h_precision'
  have h_ΓXX_mul_P : ΓXX * P = 1 + ΓXX * G * K := by
    simp only [G, P, Matrix.mul_add, Matrix.mul_nonsing_inv ΓXX hΓXX_det]
    rw [add_comm]
    simp only [Matrix.mul_assoc]
  have h_ΓXX_split : ΓXX = P⁻¹ + ΓXX * G * K * P⁻¹ := by
    calc
      ΓXX = ΓXX * (P * P⁻¹) := by
        rw [Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = (ΓXX * P) * P⁻¹ := by simp [Matrix.mul_assoc]
      _ = (1 + ΓXX * G * K) * P⁻¹ := by rw [h_ΓXX_mul_P]
      _ = P⁻¹ + ΓXX * G * K * P⁻¹ := by
        rw [Matrix.add_mul, Matrix.one_mul]
  have h_cancel : ΓXX - ΓXX * G * K * P⁻¹ = P⁻¹ := by
    exact sub_eq_iff_eq_add.mpr h_ΓXX_split
  calc
    ΓXX * Kᵀ * (K * ΓXX * Kᵀ + C_N)⁻¹
        = ΓXX * Kᵀ * (C_N + K * ΓXX * Kᵀ)⁻¹ := by rw [add_comm (K * ΓXX * Kᵀ) C_N]
    _ = ΓXX * Kᵀ * (C_N⁻¹ - C_N⁻¹ * K * P⁻¹ * Kᵀ * C_N⁻¹) := by rw [h_woodbury]
    _ = ΓXX * G - ΓXX * G * K * P⁻¹ * G := by
      simp only [G, Matrix.mul_sub, Matrix.mul_assoc]
    _ = (ΓXX - ΓXX * G * K * P⁻¹) * G := by
      exact (Matrix.sub_mul ΓXX (ΓXX * G * K * P⁻¹) G).symm
    _ = P⁻¹ * G := by rw [h_cancel]
    _ = P⁻¹ * Kᵀ * C_N⁻¹ := by
      rw [Matrix.mul_assoc]

/-- For a unit matrix `A` and rectangular factors `U` and `V`, the update
`A + U * V` is a unit exactly when `1 + V * A⁻¹ * U` is a unit. -/
theorem isUnit_add_mul_iff_isUnit_one_add_mul
    {R : Type*} [CommRing R]
    (A : Matrix n n R) (U : Matrix n m R) (V : Matrix m n R) (hA : IsUnit A) :
    IsUnit (A + U * V) ↔ IsUnit (1 + V * A⁻¹ * U) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_add_mul U V hdet,
    IsUnit.mul_iff, and_iff_right hdet]

section

variable {k : Type u} [Fintype k] [DecidableEq k]
variable {α : Type v} [Field α]

private theorem rankOneUpdate_schurEntry
    (A : Matrix k k α) (u v : k → α) :
    (Matrix.replicateRow Unit v * A⁻¹ * Matrix.replicateCol Unit u) () () =
      v ⬝ᵥ (A⁻¹ *ᵥ u) := by
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec]
  exact Matrix.replicateRow_mul_replicateCol_apply v (A⁻¹ *ᵥ u) () ()

private theorem rankOneUpdate_schur_isUnit
    (A : Matrix k k α) (u v : k → α)
    (hScalar : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    IsUnit
      ((1 : Matrix Unit Unit α)⁻¹
        + Matrix.replicateRow Unit v * A⁻¹ * Matrix.replicateCol Unit u) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
  simp only [Matrix.one_apply_eq, inv_one, add_apply]
  rw [rankOneUpdate_schurEntry A u v]
  exact isUnit_iff_ne_zero.mpr hScalar

private theorem rankOneUpdate_correction_eq
    (A : Matrix k k α) (u v : k → α) :
    A⁻¹ * Matrix.replicateCol Unit u *
        Matrix.diagonal (fun _ : Unit ↦ (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹) *
        Matrix.replicateRow Unit v * A⁻¹ =
      (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  let D : Matrix Unit Unit α :=
    Matrix.diagonal (fun _ : Unit ↦ (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹)
  have hcol : A⁻¹ * Matrix.replicateCol Unit u = Matrix.replicateCol Unit (A⁻¹ *ᵥ u) := by
    simpa using (show
      Matrix.replicateCol Unit (A⁻¹ *ᵥ u) = A⁻¹ * Matrix.replicateCol Unit u from
        Matrix.replicateCol_mulVec A⁻¹ u).symm
  have hrow : Matrix.replicateRow Unit v * A⁻¹ = Matrix.replicateRow Unit (v ᵥ* A⁻¹) := by
    simpa using (show
      Matrix.replicateRow Unit (v ᵥ* A⁻¹) = Matrix.replicateRow Unit v * A⁻¹ from
        Matrix.replicateRow_vecMul A⁻¹ v).symm
  calc
    A⁻¹ * Matrix.replicateCol Unit u * D * Matrix.replicateRow Unit v * A⁻¹ =
        (A⁻¹ * Matrix.replicateCol Unit u * D) * (Matrix.replicateRow Unit v * A⁻¹) := by
          exact Matrix.mul_assoc _ _ _
    _ = (Matrix.replicateCol Unit (A⁻¹ *ᵥ u) * D) * Matrix.replicateRow Unit (v ᵥ* A⁻¹) := by
          rw [hcol, hrow]
    _ = (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
          ext i j
          simp [D, Matrix.vecMulVec, Matrix.mul_apply, mul_assoc]
          ac_rfl

/-- If `A` is nonsingular and `1 + v ⬝ᵥ (A⁻¹ *ᵥ u)` is nonzero, then the
rank-one update `A + Matrix.vecMulVec u v` is nonsingular. -/
theorem isUnit_add_vecMulVec
    (A : Matrix k k α) (u v : k → α)
    (hA : IsUnit A)
    (hScalar : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    IsUnit (A + Matrix.vecMulVec u v) := by
  rw [Matrix.vecMulVec_eq Unit]
  apply (Matrix.isUnit_add_mul_iff_isUnit_one_add_mul A _ _ hA).mpr
  simpa only [inv_one] using rankOneUpdate_schur_isUnit A u v hScalar

/-- The Sherman–Morrison formula gives the nonsingular inverse of `A + Matrix.vecMulVec u v`
when `A` is nonsingular and `1 + v ⬝ᵥ (A⁻¹ *ᵥ u)` is nonzero. The correction to `A⁻¹`
is the outer product of `A⁻¹ *ᵥ u` and `v ᵥ* A⁻¹` scaled by the inverse of this scalar. -/
theorem inv_add_vecMulVec
    (A : Matrix k k α) (u v : k → α)
    (hA : IsUnit A)
    (hScalar : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  let U : Matrix k Unit α := Matrix.replicateCol Unit u
  let V : Matrix Unit k α := Matrix.replicateRow Unit v
  have hSchur : IsUnit ((1 : Matrix Unit Unit α)⁻¹ + V * A⁻¹ * U) := by
    simpa [U, V] using rankOneUpdate_schur_isUnit A u v hScalar
  have hWoodbury :
      (A + U * (1 : Matrix Unit Unit α) * V)⁻¹ =
        A⁻¹ - A⁻¹ * U * ((1 : Matrix Unit Unit α)⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ :=
    Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix Unit Unit α) V hA isUnit_one hSchur
  have hSchurEq :
      (1 : Matrix Unit Unit α)⁻¹ + V * A⁻¹ * U =
        Matrix.diagonal (fun _ : Unit ↦ 1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
    ext ⟨⟩ ⟨⟩
    simp only [inv_one, add_apply, one_apply_eq, diagonal_apply_eq, U, V,
      rankOneUpdate_schurEntry]
  have hSchurInv :
      ((1 : Matrix Unit Unit α)⁻¹ + V * A⁻¹ * U)⁻¹ =
        Matrix.diagonal (fun _ : Unit ↦ (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹) := by
    rw [hSchurEq, Matrix.inv_subsingleton]
    simp only [diagonal_apply_eq, Ring.inverse_eq_inv]
  rw [hSchurInv] at hWoodbury
  simpa only [U, V, Matrix.mul_one, ← Matrix.vecMulVec_eq Unit u v,
    rankOneUpdate_correction_eq] using hWoodbury

end

end Matrix
