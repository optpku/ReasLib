/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.PosDef
import ReasLib.LinearAlgebra.Matrix.OrthogonalTransport

/-!
# Quadratic forms in a positive definite eigenbasis

The inverse of a real positive definite matrix `G` is diagonal in the orthonormal
eigenbasis of `G`, with reciprocal eigenvalues on the diagonal. In that basis,
the squared Euclidean norm and the quadratic forms of `G` and `G⁻¹` are sums of
squared coordinates weighted by ones, eigenvalues, and reciprocal eigenvalues,
respectively.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

open scoped Matrix BigOperators

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Matrix ι ι ℝ} (hG : G.PosDef)

/-- In the orthonormal eigenbasis of a real positive-definite matrix `G`, its inverse
is diagonal with the reciprocals of the eigenvalues of `G`. -/
theorem star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary :
    let U : Matrix.unitaryGroup ι ℝ := hG.isHermitian.eigenvectorUnitary
    (star (U : Matrix ι ι ℝ)) * G⁻¹ * (U : Matrix ι ι ℝ) =
      diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹) := by
  let U : Matrix.unitaryGroup ι ℝ := hG.isHermitian.eigenvectorUnitary
  have hDiag :
      (star (U : Matrix ι ι ℝ)) * G * (U : Matrix ι ι ℝ) =
        diagonal (fun i => hG.isHermitian.eigenvalues i) := by
    -- First diagonalize `G` itself in its orthonormal eigenbasis.
    simpa [U, Unitary.conjStarAlgAut_apply] using
      hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hDet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hInner :
      (U : Matrix ι ι ℝ) *
          (star (U : Matrix ι ι ℝ) *
            (G⁻¹ * (U : Matrix ι ι ℝ))) =
        G⁻¹ * (U : Matrix ι ι ℝ) := by
    -- Cancel the `U * star U` pair before taking the right inverse.
    calc
      (U : Matrix ι ι ℝ) *
          (star (U : Matrix ι ι ℝ) *
            (G⁻¹ * (U : Matrix ι ι ℝ))) =
          ((U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ)) *
            (G⁻¹ * (U : Matrix ι ι ℝ)) := by
        rw [Matrix.mul_assoc]
      _ = 1 * (G⁻¹ * (U : Matrix ι ι ℝ)) := by
        rw [U.2.2]
      _ = G⁻¹ * (U : Matrix ι ι ℝ) := by
        simp
  have hAssocInv :
      ((star (U : Matrix ι ι ℝ)) * G * (U : Matrix ι ι ℝ)) *
          ((star (U : Matrix ι ι ℝ)) * G⁻¹ * (U : Matrix ι ι ℝ)) =
        (star (U : Matrix ι ι ℝ)) *
          (G * (G⁻¹ * (U : Matrix ι ι ℝ))) := by
    -- Reassociate the middle `U * star U` block and then cancel it with `hInner`.
    simpa [Matrix.mul_assoc] using
      congrArg
        (fun M : Matrix ι ι ℝ ↦
          (star (U : Matrix ι ι ℝ)) * (G * M))
        hInner
  have hRightInv :
      diagonal (fun i => hG.isHermitian.eigenvalues i) *
          ((star (U : Matrix ι ι ℝ)) * G⁻¹ *
            (U : Matrix ι ι ℝ)) = 1 := by
    -- The conjugated inverse is the right inverse of the conjugated diagonal model of `G`.
    calc
      diagonal (fun i => hG.isHermitian.eigenvalues i) *
          ((star (U : Matrix ι ι ℝ)) * G⁻¹ *
            (U : Matrix ι ι ℝ)) =
          ((star (U : Matrix ι ι ℝ)) * G *
            (U : Matrix ι ι ℝ)) *
            ((star (U : Matrix ι ι ℝ)) * G⁻¹ *
              (U : Matrix ι ι ℝ)) := by
        rw [← hDiag]
      _ = (star (U : Matrix ι ι ℝ)) *
            (G * (G⁻¹ * (U : Matrix ι ι ℝ))) := by
        rw [hAssocInv]
      _ = (star (U : Matrix ι ι ℝ)) *
            (((G * G⁻¹) * (U : Matrix ι ι ℝ))) := by
        rw [Matrix.mul_assoc]
      _ = (star (U : Matrix ι ι ℝ)) *
            (1 * (U : Matrix ι ι ℝ)) := by
        rw [Matrix.mul_nonsing_inv G hDet]
      _ = 1 := by
        rw [one_mul]
        exact U.2.1
  have hInv :
      (diagonal (fun i => hG.isHermitian.eigenvalues i))⁻¹ =
        (star (U : Matrix ι ι ℝ)) * G⁻¹ *
          (U : Matrix ι ι ℝ) := by
    exact Matrix.inv_eq_right_inv hRightInv
  calc
    (star (U : Matrix ι ι ℝ)) * G⁻¹ *
        (U : Matrix ι ι ℝ) =
        (diagonal (fun i => hG.isHermitian.eigenvalues i))⁻¹ := by
      simpa using hInv.symm
    _ = diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      have hPointwise : (fun i ↦ hG.isHermitian.eigenvalues i *
          (hG.isHermitian.eigenvalues i)⁻¹) = fun _ ↦ (1 : ℝ) := by
        funext i
        exact mul_inv_cancel₀ (hG.eigenvalues_pos i).ne'
      rw [hPointwise, Matrix.diagonal_one]

/-- In the orthonormal eigenbasis of a real positive-definite matrix `G`, the squared norm
and the quadratic forms of `G` and `G⁻¹` are sums of squared coordinates with weights
`1`, the eigenvalues, and their reciprocals, respectively. -/
theorem quadratic_forms_in_eigenbasis
    (x : ι → ℝ) :
    let U : Matrix.unitaryGroup ι ℝ := hG.isHermitian.eigenvectorUnitary
    let y : ι → ℝ := (star (U : Matrix ι ι ℝ)) *ᵥ x
    x ⬝ᵥ x = ∑ i, (y i)^2 ∧
      x ⬝ᵥ (G *ᵥ x) = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 ∧
      x ⬝ᵥ (G⁻¹ *ᵥ x) = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 := by
  let U : Matrix.unitaryGroup ι ℝ := hG.isHermitian.eigenvectorUnitary
  let y : ι → ℝ := (star (U : Matrix ι ι ℝ)) *ᵥ x
  let D : Matrix ι ι ℝ := diagonal (fun i => hG.isHermitian.eigenvalues i)
  let Dinv : Matrix ι ι ℝ :=
    diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹)
  have hxrepr : x = (U : Matrix ι ι ℝ) *ᵥ y := by
    -- Recover the original vector by undoing the unitary change of coordinates.
    calc
      x = (1 : Matrix ι ι ℝ) *ᵥ x := by
        symm
        exact Matrix.one_mulVec x
      _ = ((U : Matrix ι ι ℝ) *
            star (U : Matrix ι ι ℝ)) *ᵥ x := by
        rw [U.2.2]
      _ = (U : Matrix ι ι ℝ) *ᵥ
            ((star (U : Matrix ι ι ℝ)) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
      _ = (U : Matrix ι ι ℝ) *ᵥ y := by
        rfl
  have hDiag :
      (star (U : Matrix ι ι ℝ)) * G * (U : Matrix ι ι ℝ) = D := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using
      hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hInvDiag :
      (star (U : Matrix ι ι ℝ)) * G⁻¹ *
        (U : Matrix ι ι ℝ) = Dinv := by
    simpa [U, Dinv] using
      star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary (G := G) (hG := hG)
  have hMul :
      G * (U : Matrix ι ι ℝ) = (U : Matrix ι ι ℝ) * D := by
    -- Left-multiply the diagonalization identity and cancel `U * star U = 1`.
    have hLeft := congrArg
      (fun M : Matrix ι ι ℝ => (U : Matrix ι ι ℝ) * M) hDiag
    have hCancel :
        (U : Matrix ι ι ℝ) *
            (star (U : Matrix ι ι ℝ) *
              (G * (U : Matrix ι ι ℝ))) =
          G * (U : Matrix ι ι ℝ) := by
      calc
        (U : Matrix ι ι ℝ) *
            (star (U : Matrix ι ι ℝ) *
              (G * (U : Matrix ι ι ℝ))) =
            ((U : Matrix ι ι ℝ) *
                star (U : Matrix ι ι ℝ)) *
              (G * (U : Matrix ι ι ℝ)) := by
          rw [Matrix.mul_assoc]
        _ = 1 * (G * (U : Matrix ι ι ℝ)) := by
          rw [U.2.2]
        _ = G * (U : Matrix ι ι ℝ) := by
          simp
    calc
      G * (U : Matrix ι ι ℝ) =
          (U : Matrix ι ι ℝ) *
            (star (U : Matrix ι ι ℝ) *
              (G * (U : Matrix ι ι ℝ))) := by
        rw [hCancel]
      _ = (U : Matrix ι ι ℝ) * D := by
        simpa [Matrix.mul_assoc] using hLeft
  have hInvMul :
      G⁻¹ * (U : Matrix ι ι ℝ) = (U : Matrix ι ι ℝ) * Dinv := by
    -- The same left-cancellation argument transports the inverse diagonalization.
    have hLeft := congrArg
      (fun M : Matrix ι ι ℝ => (U : Matrix ι ι ℝ) * M) hInvDiag
    have hCancel :
        (U : Matrix ι ι ℝ) *
            (star (U : Matrix ι ι ℝ) *
              (G⁻¹ * (U : Matrix ι ι ℝ))) =
          G⁻¹ * (U : Matrix ι ι ℝ) := by
      calc
        (U : Matrix ι ι ℝ) *
            (star (U : Matrix ι ι ℝ) *
              (G⁻¹ * (U : Matrix ι ι ℝ))) =
            ((U : Matrix ι ι ℝ) *
                star (U : Matrix ι ι ℝ)) *
              (G⁻¹ * (U : Matrix ι ι ℝ)) := by
          rw [Matrix.mul_assoc]
        _ = 1 * (G⁻¹ * (U : Matrix ι ι ℝ)) := by
          rw [U.2.2]
        _ = G⁻¹ * (U : Matrix ι ι ℝ) := by
          simp
    calc
      G⁻¹ * (U : Matrix ι ι ℝ) =
          (U : Matrix ι ι ℝ) *
            (star (U : Matrix ι ι ℝ) *
              (G⁻¹ * (U : Matrix ι ι ℝ))) := by
        rw [hCancel]
      _ = (U : Matrix ι ι ℝ) * Dinv := by
        simpa [Matrix.mul_assoc] using hLeft
  have hMulVec :
      G *ᵥ ((U : Matrix ι ι ℝ) *ᵥ y) =
        (U : Matrix ι ι ℝ) *ᵥ (D *ᵥ y) := by
    -- Apply the transported matrix identity to the coordinate vector `y`.
    calc
      G *ᵥ ((U : Matrix ι ι ℝ) *ᵥ y) =
          (G * (U : Matrix ι ι ℝ)) *ᵥ y := by
        rw [Matrix.mulVec_mulVec]
      _ = ((U : Matrix ι ι ℝ) * D) *ᵥ y := by
        rw [hMul]
      _ = (U : Matrix ι ι ℝ) *ᵥ (D *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec]
  have hInvMulVec :
      G⁻¹ *ᵥ ((U : Matrix ι ι ℝ) *ᵥ y) =
        (U : Matrix ι ι ℝ) *ᵥ (Dinv *ᵥ y) := by
    -- The inverse quadratic form transports in the same way.
    calc
      G⁻¹ *ᵥ ((U : Matrix ι ι ℝ) *ᵥ y) =
          (G⁻¹ * (U : Matrix ι ι ℝ)) *ᵥ y := by
        rw [Matrix.mulVec_mulVec]
      _ = ((U : Matrix ι ι ℝ) * Dinv) *ᵥ y := by
        rw [hInvMul]
      _ = (U : Matrix ι ι ℝ) *ᵥ (Dinv *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec]
  refine ⟨?_, ?_⟩
  · -- The Euclidean norm is preserved by the unitary eigenbasis change.
    calc
      x ⬝ᵥ x =
          ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
            ((U : Matrix ι ι ℝ) *ᵥ y) := by
        rw [hxrepr]
      _ = y ⬝ᵥ y := by
        exact Matrix.dotProduct_mulVec_eq_of_mem_orthogonalGroup (U : Matrix ι ι ℝ) U.2 y y
      _ = ∑ i, (y i)^2 := by
        simp [dotProduct, pow_two]
  · refine ⟨?_, ?_⟩
    · -- Rewrite the `G`-quadratic form into the diagonal eigenvalue model.
      calc
        x ⬝ᵥ (G *ᵥ x) =
            ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
              (G *ᵥ ((U : Matrix ι ι ℝ) *ᵥ y)) := by
          rw [hxrepr]
        _ = ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
              ((U : Matrix ι ι ℝ) *ᵥ (D *ᵥ y)) := by
          rw [hMulVec]
        _ = y ⬝ᵥ (D *ᵥ y) := by
          exact Matrix.dotProduct_mulVec_eq_of_mem_orthogonalGroup (U : Matrix ι ι ℝ) U.2 y (D *ᵥ y)
        _ = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 := by
          simp [D, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_left_comm]
    · -- Rewrite the `G⁻¹`-quadratic form into the diagonal inverse-eigenvalue model.
      calc
        x ⬝ᵥ (G⁻¹ *ᵥ x) =
            ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
              (G⁻¹ *ᵥ ((U : Matrix ι ι ℝ) *ᵥ y)) := by
          rw [hxrepr]
        _ = ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
              ((U : Matrix ι ι ℝ) *ᵥ (Dinv *ᵥ y)) := by
          rw [hInvMulVec]
        _ = y ⬝ᵥ (Dinv *ᵥ y) := by
          exact Matrix.dotProduct_mulVec_eq_of_mem_orthogonalGroup (U : Matrix ι ι ℝ) U.2 y (Dinv *ᵥ y)
        _ = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 := by
          simp [Dinv, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_left_comm]

end Matrix.PosDef
