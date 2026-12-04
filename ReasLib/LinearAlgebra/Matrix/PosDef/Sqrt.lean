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
public import Mathlib.Analysis.Matrix.Spectrum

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

/-- The square-root conjugate
`CFC.sqrt Hk * G * CFC.sqrt Hk` is positive definite. -/
theorem sqrtCongruence_posDef
    {G Hk : Matrix n n ℝ} (hGpos : G.PosDef) (hHkpos : Hk.PosDef) :
    (CFC.sqrt Hk * G * CFC.sqrt Hk).PosDef := by
  have hS := hHkpos.cfcSqrt
  have hSsymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq] using
    hGpos.conjTranspose_mul_mul_same
      (B := CFC.sqrt Hk) (Matrix.mulVec_injective_of_isUnit hS.isUnit)

/-- Pointwise real-spectrum membership is preserved between
`Hk * G` and its square-root conjugate `CFC.sqrt Hk * G * CFC.sqrt Hk`. -/
theorem mem_spectrum_sqrtCongruence_iff
    {G Hk : Matrix n n ℝ} (hHkpos : Hk.PosDef) (μ : ℝ) :
    let S : Matrix n n ℝ := CFC.sqrt Hk
    let T : Matrix n n ℝ := S * G * S
    μ ∈ spectrum ℝ T ↔ μ ∈ spectrum ℝ (Hk * G) := by
  dsimp
  have hSunit := hHkpos.cfcSqrt.isUnit
  let u : (Matrix n n ℝ)ˣ := hSunit.unit
  have hu : (↑u : Matrix n n ℝ) = CFC.sqrt Hk := hSunit.unit_spec
  have hSq : ((↑u : Matrix n n ℝ) ^ (2 : ℕ)) = Hk := by
    -- The square root squares back to `Hk`.
    simpa [hu, pow_two] using CFC.sq_sqrt Hk hHkpos.posSemidef.nonneg
  have hSpec :
      spectrum ℝ ((CFC.sqrt Hk) * G * (CFC.sqrt Hk)) = spectrum ℝ (Hk * G) := by
    -- View `sqrt(Hk) * G * sqrt(Hk)` as the unit conjugate of `Hk * G`.
    calc
      spectrum ℝ ((CFC.sqrt Hk) * G * (CFC.sqrt Hk))
          = spectrum ℝ ((↑u⁻¹ : Matrix n n ℝ) * (Hk * G) * (↑u : Matrix n n ℝ)) := by
              congr 1
              calc
                (CFC.sqrt Hk) * G * (CFC.sqrt Hk)
                    = (↑u : Matrix n n ℝ) * G * (↑u : Matrix n n ℝ) := by rw [hu]
                _ = (↑u⁻¹ : Matrix n n ℝ) * ((((↑u : Matrix n n ℝ) ^ (2 : ℕ)) * G)) * (↑u : Matrix n n ℝ) := by
                      calc
                        (↑u : Matrix n n ℝ) * G * (↑u : Matrix n n ℝ)
                            = (1 : Matrix n n ℝ) * ((↑u : Matrix n n ℝ) * G) * (↑u : Matrix n n ℝ) := by simp
                        _ = ((↑u⁻¹ : Matrix n n ℝ) * (↑u : Matrix n n ℝ)) * ((↑u : Matrix n n ℝ) * G) *
                              (↑u : Matrix n n ℝ) := by simp
                        _ = (↑u⁻¹ : Matrix n n ℝ) * ((↑u : Matrix n n ℝ) * ((↑u : Matrix n n ℝ) * G)) *
                              (↑u : Matrix n n ℝ) := by simp [mul_assoc]
                        _ = (↑u⁻¹ : Matrix n n ℝ) * ((((↑u : Matrix n n ℝ) * (↑u : Matrix n n ℝ)) * G)) *
                              (↑u : Matrix n n ℝ) := by simp [mul_assoc]
                        _ = (↑u⁻¹ : Matrix n n ℝ) * ((((↑u : Matrix n n ℝ) ^ (2 : ℕ)) * G)) *
                              (↑u : Matrix n n ℝ) := by simp [pow_two]
                _ = (↑u⁻¹ : Matrix n n ℝ) * (Hk * G) * (↑u : Matrix n n ℝ) := by rw [hSq]
      _ = spectrum ℝ (Hk * G) := by
            simpa using
              (spectrum.units_conjugate' (R := ℝ) (a := Hk * G) (u := u))
  simp only [hSpec]

/-- The inverse denominator `gkᵀ G⁻¹ gk` becomes
`zᵀ T⁻¹ z` in the square-root conjugate coordinates. -/
theorem sqrtCongruence_inverseForm
    {G Hk : Matrix n n ℝ} {gk : EuclideanSpace ℝ n} (hGpos : G.PosDef) (hHkpos : Hk.PosDef) :
    let S : Matrix n n ℝ := CFC.sqrt Hk
    let T : Matrix n n ℝ := S * G * S
    let z : n → ℝ := (Matrix.toEuclideanLin S gk).ofLp
    dotProduct gk (Matrix.toEuclideanLin G⁻¹ gk) = z ⬝ᵥ (T⁻¹ *ᵥ z) := by
  dsimp
  have hSunit := hHkpos.cfcSqrt.isUnit
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  have hSsymm := (Matrix.isHermitian_iff_isSymm.mp hHkpos.cfcSqrt.isHermitian).eq
  have hSinvSymm : ((CFC.sqrt Hk)⁻¹).transpose = (CFC.sqrt Hk)⁻¹ := by
    -- Symmetry is preserved by inversion.
    simpa [hSsymm] using
      (Matrix.transpose_nonsing_inv (A := CFC.sqrt Hk))
  have hInv :
      ((CFC.sqrt Hk) * G * (CFC.sqrt Hk))⁻¹ =
        (CFC.sqrt Hk)⁻¹ * G⁻¹ * (CFC.sqrt Hk)⁻¹ := by
    -- The inverse of the conjugated matrix is the conjugate of the inverse.
    rw [mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  let zVec : EuclideanSpace ℝ n := Matrix.toEuclideanLin (CFC.sqrt Hk) gk
  have hRecover :
      Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ zVec = gk := by
    -- Applying the inverse square root to `z` recovers the original gradient vector.
    simpa [zVec, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
  have hCore :
      dotProduct gk (Matrix.toEuclideanLin G⁻¹ gk) =
        zVec.ofLp ⬝ᵥ ((((CFC.sqrt Hk) * G * (CFC.sqrt Hk))⁻¹) *ᵥ zVec.ofLp) := by
    -- Transport the inverse quadratic form through the inverse square root.
    rw [← hRecover, hInv]
    calc
      dotProduct (Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ zVec)
          (Matrix.toEuclideanLin G⁻¹ (Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ zVec))
        = ((CFC.sqrt Hk)⁻¹ *ᵥ zVec.ofLp) ⬝ᵥ (G⁻¹ *ᵥ (((CFC.sqrt Hk)⁻¹) *ᵥ zVec.ofLp)) := by
            simp [zVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = ((((CFC.sqrt Hk)⁻¹) *ᵥ zVec.ofLp) ᵥ* G⁻¹) ⬝ᵥ (((CFC.sqrt Hk)⁻¹) *ᵥ zVec.ofLp) := by
            rw [Matrix.dotProduct_mulVec]
      _ = (zVec.ofLp ᵥ* (((CFC.sqrt Hk)⁻¹).transpose * G⁻¹)) ⬝ᵥ
            (((CFC.sqrt Hk)⁻¹) *ᵥ zVec.ofLp) := by
              rw [Matrix.vecMul_mulVec]
      _ = zVec.ofLp ⬝ᵥ (((((CFC.sqrt Hk)⁻¹).transpose * G⁻¹) * (CFC.sqrt Hk)⁻¹) *ᵥ zVec.ofLp) := by
            rw [← Matrix.dotProduct_mulVec]
            simp [Matrix.mulVec_mulVec, mul_assoc]
      _ = zVec.ofLp ⬝ᵥ ((((CFC.sqrt Hk)⁻¹ * G⁻¹ * (CFC.sqrt Hk)⁻¹) *ᵥ zVec.ofLp)) := by
            rw [hSinvSymm]
  simpa [zVec] using hCore

/-- The numerator `gkᵀ Hk gk` is the Euclidean square
`zᵀ z` for `z = sqrt(Hk) gk`. -/
theorem sqrtCongruence_normSq
    {Hk : Matrix n n ℝ} {gk : EuclideanSpace ℝ n} (hHkpos : Hk.PosDef) :
    let S : Matrix n n ℝ := CFC.sqrt Hk
    let z : n → ℝ := (Matrix.toEuclideanLin S gk).ofLp
    dotProduct gk (Matrix.toEuclideanLin Hk gk) = z ⬝ᵥ z := by
  dsimp
  have hSsymm := (Matrix.isHermitian_iff_isSymm.mp hHkpos.cfcSqrt.isHermitian).eq
  have hSq : CFC.sqrt Hk * CFC.sqrt Hk = Hk := by
    -- Expand `Hk` as the square of its positive square root.
    simpa [pow_two] using CFC.sq_sqrt Hk hHkpos.posSemidef.nonneg
  -- Move one `sqrt(Hk)` factor across the dot product and rewrite the remaining vector as `z`.
  calc
    dotProduct gk (Matrix.toEuclideanLin Hk gk)
        = dotProduct gk (Hk *ᵥ gk.ofLp) := by rfl
    _ = dotProduct gk (((CFC.sqrt Hk * CFC.sqrt Hk) *ᵥ gk.ofLp)) := by rw [hSq]
    _ = dotProduct gk ((CFC.sqrt Hk) *ᵥ ((CFC.sqrt Hk) *ᵥ gk.ofLp)) := by
          rw [Matrix.mulVec_mulVec]
    _ = ((CFC.sqrt Hk) *ᵥ gk.ofLp) ⬝ᵥ ((CFC.sqrt Hk) *ᵥ gk.ofLp) := by
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hSsymm] using
            (Matrix.dotProduct_transpose_mulVec (A := CFC.sqrt Hk)
              (x := gk.ofLp) (y := (CFC.sqrt Hk) *ᵥ gk.ofLp))
    _ = ((Matrix.toEuclideanLin (CFC.sqrt Hk) gk).ofLp) ⬝ᵥ
          ((Matrix.toEuclideanLin (CFC.sqrt Hk) gk).ofLp) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The forward denominator
`(Hk gk)ᵀ G (Hk gk)` becomes `zᵀ T z` in the square-root conjugate coordinates. -/
theorem sqrtCongruence_forwardForm
    {G Hk : Matrix n n ℝ} {gk : EuclideanSpace ℝ n} (hHkpos : Hk.PosDef) :
    let S : Matrix n n ℝ := CFC.sqrt Hk
    let T : Matrix n n ℝ := S * G * S
    let z : n → ℝ := (Matrix.toEuclideanLin S gk).ofLp
    dotProduct (Matrix.toEuclideanLin Hk gk)
      (Matrix.toEuclideanLin G (Matrix.toEuclideanLin Hk gk)) = z ⬝ᵥ (T *ᵥ z) := by
  dsimp
  have hSsymm := (Matrix.isHermitian_iff_isSymm.mp hHkpos.cfcSqrt.isHermitian).eq
  have hSq : CFC.sqrt Hk * CFC.sqrt Hk = Hk := by
    -- Expand `Hk` as the square of its positive square root.
    simpa [pow_two] using CFC.sq_sqrt Hk hHkpos.posSemidef.nonneg
  let z0 : n → ℝ := (Matrix.toEuclideanLin (CFC.sqrt Hk) gk).ofLp
  have hHkgk :
      Matrix.toEuclideanLin Hk gk = Matrix.toEuclideanLin (CFC.sqrt Hk) (Matrix.toEuclideanLin (CFC.sqrt Hk) gk) := by
    -- Rewrite the Newton-like image through two consecutive square-root actions.
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hSq, Matrix.mulVec_mulVec]
  -- Move one `sqrt(Hk)` factor across the dot product to obtain the `zᵀ T z` form.
  calc
    dotProduct (Matrix.toEuclideanLin Hk gk)
        (Matrix.toEuclideanLin G (Matrix.toEuclideanLin Hk gk))
      = dotProduct
          (Matrix.toEuclideanLin (CFC.sqrt Hk) (Matrix.toEuclideanLin (CFC.sqrt Hk) gk))
          (Matrix.toEuclideanLin G
            (Matrix.toEuclideanLin (CFC.sqrt Hk) (Matrix.toEuclideanLin (CFC.sqrt Hk) gk))) := by
            rw [hHkgk]
    _ = z0 ⬝ᵥ (((CFC.sqrt Hk).transpose * G * CFC.sqrt Hk) *ᵥ z0) := by
          -- Normalize the bilinear form through row-vector association before flattening `T`.
          calc
            dotProduct
                (Matrix.toEuclideanLin (CFC.sqrt Hk) (Matrix.toEuclideanLin (CFC.sqrt Hk) gk))
                (Matrix.toEuclideanLin G
                  (Matrix.toEuclideanLin (CFC.sqrt Hk) (Matrix.toEuclideanLin (CFC.sqrt Hk) gk)))
              = ((CFC.sqrt Hk) *ᵥ z0) ⬝ᵥ (G *ᵥ ((CFC.sqrt Hk) *ᵥ z0)) := by
                  simp [z0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            _ = (((CFC.sqrt Hk) *ᵥ z0) ᵥ* G) ⬝ᵥ ((CFC.sqrt Hk) *ᵥ z0) := by
                  rw [Matrix.dotProduct_mulVec]
            _ = (z0 ᵥ* ((CFC.sqrt Hk).transpose * G)) ⬝ᵥ ((CFC.sqrt Hk) *ᵥ z0) := by
                  rw [Matrix.vecMul_mulVec]
            _ = z0 ⬝ᵥ (((CFC.sqrt Hk).transpose * G * CFC.sqrt Hk) *ᵥ z0) := by
                  rw [← Matrix.dotProduct_mulVec]
                  simp [Matrix.mulVec_mulVec, mul_assoc]
    _ = z0 ⬝ᵥ (((CFC.sqrt Hk) * G * CFC.sqrt Hk) *ᵥ z0) := by
          rw [hSsymm]

/-- Attained lower and upper bounds on the real spectrum of `Hk * G` are the extreme
eigenvalues of the positive-definite representative `CFC.sqrt Hk * G * CFC.sqrt Hk`. -/
theorem sqrtCongruence_eigenvalue_extrema
    {G Hk : Matrix n n ℝ} (hHkpos : Hk.PosDef)
    {lambda1 lambdaN : ℝ}
    (hTpos : (CFC.sqrt Hk * G * CFC.sqrt Hk).PosDef)
    (hlambda1 : lambda1 ∈ spectrum ℝ (Hk * G))
    (hlambdaN : lambdaN ∈ spectrum ℝ (Hk * G))
    (hSpectrum : spectrum ℝ (Hk * G) ⊆ Set.Icc lambdaN lambda1) :
    IsGreatest
        (Set.range (hTpos.isHermitian.eigenvalues))
        lambda1 ∧
      IsLeast
        (Set.range (hTpos.isHermitian.eigenvalues))
        lambdaN := by
  have hMem (μ : ℝ) :
      μ ∈ Set.range hTpos.isHermitian.eigenvalues ↔ μ ∈ spectrum ℝ (Hk * G) := by
    rw [← hTpos.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact mem_spectrum_sqrtCongruence_iff hHkpos μ
  exact ⟨⟨(hMem lambda1).2 hlambda1, fun _ hμ ↦ (hSpectrum ((hMem _).1 hμ)).2⟩,
    ⟨(hMem lambdaN).2 hlambdaN, fun _ hμ ↦ (hSpectrum ((hMem _).1 hμ)).1⟩⟩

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
