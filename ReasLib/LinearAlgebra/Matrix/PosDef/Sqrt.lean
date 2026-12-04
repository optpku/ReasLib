/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ReasLib.Analysis.InnerProductSpace.Congruence

public section

/-!
# Square roots of positive-definite matrices

This module specializes the matrix continuous functional calculus to real positive-definite
matrices and exposes the resulting coordinate change through the generic congruence API.
-/

noncomputable section

universe u

open scoped MatrixOrder

namespace Matrix.PosDef

variable {n : Type u} [Fintype n]

open scoped Classical in
/-- The continuous-functional-calculus square root of a positive-definite real matrix is positive
definite. -/
theorem cfcSqrt {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  exact Matrix.IsStrictlyPositive.posDef (hA.isStrictlyPositive.sqrt A)

variable [DecidableEq n]

/-- The positive square root, transported to Euclidean space, is an invertible coordinate change. -/
noncomputable def sqrtEquiv {A : Matrix n n ℝ} (hA : A.PosDef) :
    EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
  ContinuousLinearEquiv.ofUnit
    ((hA.cfcSqrt.isUnit.map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ))).unit)

/-- The endomorphism underlying `sqrtEquiv` is the Euclidean realization of the matrix square
root. -/
@[simp]
theorem sqrtEquiv_toContinuousLinearMap {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.sqrtEquiv.toContinuousLinearMap =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) (CFC.sqrt A) := by
  exact (hA.cfcSqrt.isUnit.map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ))).unit_spec

/-- The Euclidean square-root equivalence is self-adjoint. -/
theorem sqrtEquiv_isSelfAdjoint {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsSelfAdjoint hA.sqrtEquiv.toContinuousLinearMap := by
  rw [hA.sqrtEquiv_toContinuousLinearMap]
  exact hA.cfcSqrt.isHermitian.isSelfAdjoint.map Matrix.toEuclideanCLM

/-- Squaring the Euclidean square-root equivalence gives the Euclidean realization of the
original matrix. -/
theorem sqrtEquiv_sq {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.sqrtEquiv.toContinuousLinearMap ^ 2 =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A := by
  rw [hA.sqrtEquiv_toContinuousLinearMap, ← map_pow,
    CFC.sq_sqrt A hA.posSemidef.nonneg]

/-- The original positive-definite matrix is the pushforward of the identity by its positive
square-root equivalence. -/
theorem sqrtEquiv_pushforward_one {A : Matrix n n ℝ} (hA : A.PosDef) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A =
      hA.sqrtEquiv.toContinuousLinearMap.pushforward 1 := by
  rw [ContinuousLinearMap.pushforward_one, hA.sqrtEquiv_isSelfAdjoint.adjoint_eq]
  rw [← hA.sqrtEquiv_sq]
  simp [pow_two, ContinuousLinearMap.mul_def]

/-- The inverse square-root coordinate change normalizes the original matrix to the identity. -/
theorem sqrtEquiv_symm_pushforward {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.sqrtEquiv.symm.toContinuousLinearMap.pushforward
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A) = 1 := by
  rw [hA.sqrtEquiv_pushforward_one]
  exact ContinuousLinearEquiv.symm_pushforward_pushforward_one hA.sqrtEquiv

end Matrix.PosDef

namespace Matrix

open scoped Matrix

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- For a positive-definite real matrix with orthogonal eigendecomposition
`M = V * diagonal eigvals * Vᵀ`, the continuous functional calculus square root is
obtained by taking the real square root of each diagonal entry. -/
theorem cfcSqrt_eq_of_orthogonal_diagonalization
    (M V : Matrix n n ℝ) (eigvals : n → ℝ) (hspd : M.PosDef)
    (hdiag : M = V * diagonal eigvals * Vᵀ) (hV : Vᵀ * V = 1) :
    CFC.sqrt M = V * diagonal (fun i ↦ Real.sqrt (eigvals i)) * Vᵀ := by
  let S := V * diagonal (fun i ↦ Real.sqrt (eigvals i)) * Vᵀ
  -- The orthogonality relation gives the inverse needed to transport positivity.
  have hV_unit : IsUnit V := IsUnit.of_mul_eq_one_right Vᵀ hV
  have hV_star : star V = Vᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  -- Pull positive semidefiniteness back to the diagonal factor.
  have hdiag_psd : (V * diagonal eigvals * Vᵀ).PosSemidef := hdiag ▸ hspd.posSemidef
  have hdiag_diag_psd : (diagonal eigvals).PosSemidef :=
    (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (U := V) (x := diagonal eigvals) hV_unit).1 <| by
        simpa only [hV_star] using hdiag_psd
  -- The diagonal entries are the eigenvalues and are therefore nonnegative.
  have heig_nonneg (i : n) : 0 ≤ eigvals i := by
    simpa only [diagonal_apply_eq] using hdiag_diag_psd.diag_nonneg (i := i)
  -- The candidate is an orthogonal conjugate of a nonnegative diagonal matrix.
  have hS_psd : S.PosSemidef := by
    simpa only [S, hV_star] using
      (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (U := V) (x := diagonal (fun i ↦ Real.sqrt (eigvals i))) hV_unit).2
        (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (eigvals i))
  -- Squaring the diagonal square root reduces to the scalar square law.
  have hdiag_sqrt_sq :
      diagonal (fun i ↦ Real.sqrt (eigvals i)) * diagonal (fun i ↦ Real.sqrt (eigvals i)) =
        diagonal eigvals := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (heig_nonneg i))
  -- Collapse the middle factor with orthogonality and recover the original matrix.
  have hS_sq : S * S = M := by
    calc
      S * S =
          V * diagonal (fun i ↦ Real.sqrt (eigvals i)) * (Vᵀ * V) *
            diagonal (fun i ↦ Real.sqrt (eigvals i)) * Vᵀ := by
              simp only [S, Matrix.mul_assoc]
      _ = V * diagonal eigvals * Vᵀ := by
            rw [hV, mul_one, Matrix.mul_assoc V, hdiag_sqrt_sq]
      _ = M := hdiag.symm
  -- The continuous functional calculus gives the unique nonnegative square root.
  exact (CFC.sqrt_eq_iff M S hspd.posSemidef.nonneg hS_psd.nonneg).2 hS_sq

/-- For a positive-definite real matrix `M = V * diagonal eigvals * Vᵀ` with
`Vᵀ * V = 1`, conjugating the diagonal matrix of square roots of the eigenvalues
by `V` gives a matrix whose square is `M`. -/
theorem orthogonal_diagonal_sqrt_sq
    (M V : Matrix n n ℝ) (eigvals : n → ℝ) (hspd : M.PosDef)
    (hdiag : M = V * diagonal eigvals * Vᵀ) (hV : Vᵀ * V = 1) :
    (V * diagonal (fun i ↦ Real.sqrt (eigvals i)) * Vᵀ) ^ 2 = M := by
  rw [← cfcSqrt_eq_of_orthogonal_diagonalization M V eigvals hspd hdiag hV]
  exact CFC.sq_sqrt M hspd.posSemidef.nonneg

/-- If a positive-definite real matrix `M` is diagonalized by a member `V` of the
orthogonal group, conjugating the diagonal matrix of square roots of the eigenvalues
by `V` gives a matrix whose square is `M`. -/
theorem orthogonal_diagonal_sqrt_sq_of_mem_orthogonalGroup
    (M V : Matrix n n ℝ) (eigvals : n → ℝ) (hspd : M.PosDef)
    (hdiag : M = V * diagonal eigvals * Vᵀ) (hV : V ∈ orthogonalGroup n ℝ) :
    (V * diagonal (fun i ↦ Real.sqrt (eigvals i)) * Vᵀ) ^ 2 = M := by
  exact orthogonal_diagonal_sqrt_sq M V eigvals hspd hdiag ((mem_orthogonalGroup_iff' n ℝ).1 hV)

end Matrix
