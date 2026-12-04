/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

/-!
# Spectral coordinates for positive definite matrices

In an orthonormal eigenbasis of a real positive definite matrix, its
inverse is diagonal with reciprocal eigenvalues. In the same coordinates,
the squared Euclidean norm and the quadratic forms of the matrix and
its inverse are sums of squared coordinates with weights `1`, the
eigenvalues, and their reciprocals, respectively.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

namespace Matrix.PosDef

open scoped BigOperators

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)

/-- In the orthonormal eigenbasis of a positive-definite real matrix `G`, the inverse
`G⁻¹` is diagonal with entries given by the reciprocals of the eigenvalues of `G`. -/
theorem star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary :
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹) := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
  have hDiag :
      (star (U : Matrix (Fin n) (Fin n) ℝ)) * G * (U : Matrix (Fin n) (Fin n) ℝ) =
        diagonal hG.isHermitian.eigenvalues := by
    -- First diagonalize `G` itself in its orthonormal eigenbasis.
    simpa [U, Unitary.conjStarAlgAut_apply] using
      hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hInner :
      (U : Matrix (Fin n) (Fin n) ℝ) *
          (star (U : Matrix (Fin n) (Fin n) ℝ) *
            (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) =
        G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) := by
    -- Cancel the `U * star U` pair before taking the right inverse.
    calc
      (U : Matrix (Fin n) (Fin n) ℝ) *
          (star (U : Matrix (Fin n) (Fin n) ℝ) *
            (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) =
          ((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)) *
            (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [Matrix.mul_assoc]
      _ = 1 * (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [U.2.2]
      _ = G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) := by
        simp
  have hAssocInv :
      ((star (U : Matrix (Fin n) (Fin n) ℝ)) * G * (U : Matrix (Fin n) (Fin n) ℝ)) *
          ((star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ)) =
        (star (U : Matrix (Fin n) (Fin n) ℝ)) *
          (G * (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) := by
    -- Reassociate the middle `U * star U` block and then cancel it with `hInner`.
    simpa [Matrix.mul_assoc] using
      congrArg
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦
          (star (U : Matrix (Fin n) (Fin n) ℝ)) * (G * M))
        hInner
  have hRightInv :
      diagonal hG.isHermitian.eigenvalues *
          ((star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ *
            (U : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    -- The conjugated inverse is the right inverse of the diagonalized model of `G`.
    calc
      diagonal hG.isHermitian.eigenvalues *
          ((star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ *
            (U : Matrix (Fin n) (Fin n) ℝ)) =
          ((star (U : Matrix (Fin n) (Fin n) ℝ)) * G *
            (U : Matrix (Fin n) (Fin n) ℝ)) *
            ((star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ *
              (U : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [← hDiag]
      _ = (star (U : Matrix (Fin n) (Fin n) ℝ)) *
            (G * (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) := by
        rw [hAssocInv]
      _ = (star (U : Matrix (Fin n) (Fin n) ℝ)) *
            (((G * G⁻¹) * (U : Matrix (Fin n) (Fin n) ℝ))) := by
        rw [Matrix.mul_assoc]
      _ = (star (U : Matrix (Fin n) (Fin n) ℝ)) *
            (1 * (U : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [Matrix.mul_nonsing_inv G hGdet]
      _ = 1 := by
        rw [Matrix.one_mul]
        exact Unitary.coe_star_mul_self U
  have hInv :
      (diagonal hG.isHermitian.eigenvalues)⁻¹ =
        (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ *
          (U : Matrix (Fin n) (Fin n) ℝ) := by
    exact Matrix.inv_eq_right_inv hRightInv
  calc
    (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ *
        (U : Matrix (Fin n) (Fin n) ℝ) =
        (diagonal hG.isHermitian.eigenvalues)⁻¹ := by
      simpa using hInv.symm
    _ = diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹) := by
      -- Reduce the diagonal inverse to pointwise scalar inversion.
      ext i j
      by_cases hij : i = j
      · subst hij
        let f : Fin n → ℝ := fun k ↦ hG.isHermitian.eigenvalues k
        have hf_ne : ∀ k, f k ≠ 0 := by
          intro k
          have hpos : 0 < f k := by
            simpa [f] using hG.eigenvalues_pos k
          exact hpos.ne'
        let u : (Fin n → ℝ)ˣ :=
          { val := f
            inv := fun k ↦ (f k)⁻¹
            val_inv := by
              funext k
              exact mul_inv_cancel₀ (hf_ne k)
            inv_val := by
              funext k
              exact inv_mul_cancel₀ (hf_ne k) }
        have hInvFun : Ring.inverse f = ↑(u⁻¹) := by
          exact Ring.inverse_unit u
        have hEntry : Ring.inverse f i = (f i)⁻¹ := by
          rw [hInvFun]
          rfl
        simpa [Matrix.inv_diagonal, f] using hEntry
      · simp [Matrix.inv_diagonal, hij]

/-- In the orthonormal eigenbasis of a positive-definite real matrix `G`, the squared
coordinates expand the Euclidean norm squared and the quadratic forms of `G` and `G⁻¹`,
with weights given by one, the eigenvalues, and their reciprocals, respectively. -/
theorem quadraticForms_in_eigenbasis
    (x : Fin n → ℝ) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
    x ⬝ᵥ x = ∑ i, (y i)^2 ∧
      x ⬝ᵥ (G *ᵥ x) = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 ∧
      x ⬝ᵥ (G⁻¹ *ᵥ x) = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
  let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal hG.isHermitian.eigenvalues
  let Dinv : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹)
  have hxrepr : x = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y := by
    -- Undo the eigenbasis change to recover the original vector.
    calc
      x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := by
        symm
        exact Matrix.one_mulVec x
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) *
            star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x := by
        rw [U.2.2]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            ((star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y := by
        rfl
  have hDiag :
      (star (U : Matrix (Fin n) (Fin n) ℝ)) * G * (U : Matrix (Fin n) (Fin n) ℝ) = D := by
    -- Diagonalize the original matrix in the chosen eigenbasis.
    simpa [U, D, Unitary.conjStarAlgAut_apply] using
      hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hInvDiag :
      (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ *
        (U : Matrix (Fin n) (Fin n) ℝ) = Dinv := by
    -- Diagonalize the inverse in the same eigenbasis.
    simpa [U, Dinv] using
      star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary (G := G) (hG := hG)
  have hMul :
      G * (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * D := by
    -- Left-multiply the diagonalization identity and cancel `U * star U = 1`.
    have hLeft := congrArg
      (fun M : Matrix (Fin n) (Fin n) ℝ => (U : Matrix (Fin n) (Fin n) ℝ) * M) hDiag
    have hCancel :
        (U : Matrix (Fin n) (Fin n) ℝ) *
            (star (U : Matrix (Fin n) (Fin n) ℝ) *
              (G * (U : Matrix (Fin n) (Fin n) ℝ))) =
          G * (U : Matrix (Fin n) (Fin n) ℝ) := by
      calc
        (U : Matrix (Fin n) (Fin n) ℝ) *
            (star (U : Matrix (Fin n) (Fin n) ℝ) *
              (G * (U : Matrix (Fin n) (Fin n) ℝ))) =
            ((U : Matrix (Fin n) (Fin n) ℝ) *
                star (U : Matrix (Fin n) (Fin n) ℝ)) *
              (G * (U : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mul_assoc]
        _ = 1 * (G * (U : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [U.2.2]
        _ = G * (U : Matrix (Fin n) (Fin n) ℝ) := by
          simp
    calc
      G * (U : Matrix (Fin n) (Fin n) ℝ) =
          (U : Matrix (Fin n) (Fin n) ℝ) *
            (star (U : Matrix (Fin n) (Fin n) ℝ) *
              (G * (U : Matrix (Fin n) (Fin n) ℝ))) := by
        rw [hCancel]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * D := by
        simpa [Matrix.mul_assoc] using hLeft
  have hInvMul :
      G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * Dinv := by
    -- Transport the inverse diagonalization in the same way.
    have hLeft := congrArg
      (fun M : Matrix (Fin n) (Fin n) ℝ => (U : Matrix (Fin n) (Fin n) ℝ) * M) hInvDiag
    have hCancel :
        (U : Matrix (Fin n) (Fin n) ℝ) *
            (star (U : Matrix (Fin n) (Fin n) ℝ) *
              (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) =
          G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) := by
      calc
        (U : Matrix (Fin n) (Fin n) ℝ) *
            (star (U : Matrix (Fin n) (Fin n) ℝ) *
              (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) =
            ((U : Matrix (Fin n) (Fin n) ℝ) *
                star (U : Matrix (Fin n) (Fin n) ℝ)) *
              (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mul_assoc]
        _ = 1 * (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [U.2.2]
        _ = G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) := by
          simp
    calc
      G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) =
          (U : Matrix (Fin n) (Fin n) ℝ) *
            (star (U : Matrix (Fin n) (Fin n) ℝ) *
              (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ))) := by
        rw [hCancel]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * Dinv := by
        simpa [Matrix.mul_assoc] using hLeft
  have hMulVec :
      G *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
        (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (D *ᵥ y) := by
    -- Apply the transported matrix identity to the coordinate vector.
    calc
      G *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
          (G * (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y := by
        rw [Matrix.mulVec_mulVec]
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) * D) *ᵥ y := by
        rw [hMul]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (D *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec]
  have hInvMulVec :
      G⁻¹ *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
        (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Dinv *ᵥ y) := by
    -- The inverse quadratic form transports in the same way.
    calc
      G⁻¹ *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
          (G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y := by
        rw [Matrix.mulVec_mulVec]
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) * Dinv) *ᵥ y := by
        rw [hInvMul]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Dinv *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec]
  refine ⟨?_, ?_⟩
  · -- The Euclidean norm is preserved by the unitary eigenbasis change.
    calc
      x ⬝ᵥ x =
          ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) ⬝ᵥ
            ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
        rw [hxrepr]
      _ = y ⬝ᵥ y := by
        exact Matrix.unitaryGroup.dotProduct_mulVec (U := U) (y := y) (z := y)
      _ = ∑ i, (y i)^2 := by
        simp [dotProduct, pow_two]
  · refine ⟨?_, ?_⟩
    · -- Rewrite the `G`-quadratic form into the diagonal eigenvalue model.
      calc
        x ⬝ᵥ (G *ᵥ x) =
            ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) ⬝ᵥ
              (G *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)) := by
          rw [hxrepr]
        _ = ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) ⬝ᵥ
              ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (D *ᵥ y)) := by
          rw [hMulVec]
        _ = y ⬝ᵥ (D *ᵥ y) := by
          exact Matrix.unitaryGroup.dotProduct_mulVec (U := U) (y := y) (z := D *ᵥ y)
        _ = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 := by
          simp [D, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_left_comm]
    · -- Rewrite the `G⁻¹`-quadratic form into the diagonal inverse-eigenvalue model.
      calc
        x ⬝ᵥ (G⁻¹ *ᵥ x) =
            ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) ⬝ᵥ
              (G⁻¹ *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)) := by
          rw [hxrepr]
        _ = ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) ⬝ᵥ
              ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Dinv *ᵥ y)) := by
          rw [hInvMulVec]
        _ = y ⬝ᵥ (Dinv *ᵥ y) := by
          exact Matrix.unitaryGroup.dotProduct_mulVec (U := U) (y := y) (z := Dinv *ᵥ y)
        _ = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 := by
          simp [Dinv, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_left_comm]

end Matrix.PosDef
