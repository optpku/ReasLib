/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orthogonal changes of coordinates for real matrices

Multiplication by an orthogonal matrix preserves dot products and Euclidean norms.
The module includes special orthogonal versions and a formulation for the Euclidean inner
product in dimension two. For an orthogonal matrix `R`, the action of `R * H * Rᵀ`
on `R *ᵥ v` is the image under `R` of the action of `H` on `v`.
For any real matrix `R` of the given square shape, multiplication on the left by `R`
and on the right by `Rᵀ` sends the self outer product of `u` to that of `R *ᵥ u`.
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

/-- An orthogonal matrix preserves the real coordinate dot product under
matrix-vector multiplication. -/
theorem dotProduct_mulVec_eq_of_mem_orthogonalGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R ∈ Matrix.orthogonalGroup n ℝ)
    (u v : n → ℝ) :
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  have hcancel : R.transpose * R = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hR
  calc
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = (u ᵥ* R.transpose) ⬝ᵥ (R *ᵥ v) := by
      rw [Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (R.transpose *ᵥ (R *ᵥ v)) :=
      (Matrix.dotProduct_mulVec u R.transpose (R *ᵥ v)).symm
    _ = u ⬝ᵥ v := by
      rw [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec]

/-- An orthogonal matrix preserves the Euclidean norm under matrix-vector
multiplication. -/
theorem norm_toLp_mulVec_eq_of_mem_orthogonalGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R ∈ Matrix.orthogonalGroup n ℝ)
    (v : n → ℝ) :
    ‖WithLp.toLp 2 (R *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hsquare : ‖WithLp.toLp 2 (R *ᵥ v)‖ ^ 2 =
      ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hleft := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (R *ᵥ v))
    have hright := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
    rw [hleft, hright]
    simpa only [dotProduct, pow_two] using
      dotProduct_mulVec_eq_of_mem_orthogonalGroup R hR v v
  nlinarith [norm_nonneg (WithLp.toLp 2 (R *ᵥ v)),
    norm_nonneg (WithLp.toLp 2 v)]

/-- A special orthogonal matrix preserves the real coordinate dot product. -/
theorem dotProduct_mulVec_eq_of_mem_specialOrthogonalGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R ∈ Matrix.specialOrthogonalGroup n ℝ)
    (u v : n → ℝ) :
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  exact dotProduct_mulVec_eq_of_mem_orthogonalGroup R
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1 u v

/-- Multiplying two real coordinate vectors by a two-dimensional special
orthogonal matrix gives a Euclidean inner product equal to their original
coordinate dot product. -/
theorem inner_toLp_mulVec_eq_of_mem_specialOrthogonalGroup
    (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u v : Fin 2 → ℝ) :
    inner ℝ (WithLp.toLp 2 (R *ᵥ u)) (WithLp.toLp 2 (R *ᵥ v)) = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [dotProduct_comm] using
    Matrix.dotProduct_mulVec_eq_of_mem_specialOrthogonalGroup R hR v u

/-- A special orthogonal matrix preserves the Euclidean norm. -/
theorem norm_toLp_mulVec_eq_of_mem_specialOrthogonalGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R ∈ Matrix.specialOrthogonalGroup n ℝ)
    (v : n → ℝ) :
    ‖WithLp.toLp 2 (R *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  exact norm_toLp_mulVec_eq_of_mem_orthogonalGroup R
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1 v

/-- Conjugating a matrix and transporting a vector by the same orthogonal
matrix commutes with matrix-vector multiplication. -/
theorem conjugate_mulVec_of_mem_orthogonalGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    (R H : Matrix n n ℝ) (hR : R ∈ Matrix.orthogonalGroup n ℝ)
    (v : n → ℝ) :
    (R * H * R.transpose) *ᵥ (R *ᵥ v) = R *ᵥ (H *ᵥ v) := by
  have hcancel : R.transpose * R = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hR
  calc
    (R * H * R.transpose) *ᵥ (R *ᵥ v) =
        (R * H) *ᵥ (R.transpose *ᵥ (R *ᵥ v)) :=
      (Matrix.mulVec_mulVec (R *ᵥ v) (R * H) R.transpose).symm
    _ = (R * H) *ᵥ ((R.transpose * R) *ᵥ v) := by
      exact congrArg ((R * H).mulVec) (Matrix.mulVec_mulVec v R.transpose R)
    _ = (R * H) *ᵥ v := by
      rw [hcancel, Matrix.one_mulVec]
    _ = R *ᵥ (H *ᵥ v) := (Matrix.mulVec_mulVec v R H).symm

/-- Conjugation transports a self outer product to the self outer product of
the transported vector. -/
theorem conjugate_vecMulVec
    {n : Type*} [Fintype n]
    (R : Matrix n n ℝ) (u : n → ℝ) :
    R * Matrix.vecMulVec u u * R.transpose =
      Matrix.vecMulVec (R *ᵥ u) (R *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

end Matrix
