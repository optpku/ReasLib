/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosSemidefCone
public import ReasLib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Semidefinite bounds for eigenvalues and the spectral radius

An interval contains every eigenvalue of a real symmetric matrix exactly when
the matrix lies between the corresponding scalar multiples of the identity
in semidefinite order. For a Hermitian matrix the real spectral radius is at
most a nonnegative scalar `τ` exactly when the matrix lies between `-τ I`
and `τ I`. In particular, the spectral radius of a real symmetric matrix is
the least nonnegative `τ` for which both `τ I - X` and `τ I + X` are
positive semidefinite.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open scoped MatrixOrder RealSymmetricMatrixSpace

noncomputable section

namespace Matrix.IsHermitian

/-- The real spectral radius of a finite Hermitian matrix is at most `τ` exactly when
`τ` is nonnegative and the matrix lies between `-τ I` and `τ I` in semidefinite order. -/
theorem toReal_spectralRadius_le_iff_order_bounds
    {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {τ : ℝ} :
    (spectralRadius ℝ A).toReal ≤ τ ↔
      0 ≤ τ ∧ -(τ • (1 : Matrix ι ι 𝕜)) ≤ A ∧ A ≤ τ • (1 : Matrix ι ι 𝕜) := by
  have lowerBound :
      -(τ • (1 : Matrix ι ι 𝕜)) ≤ A ↔ ∀ x ∈ spectrum ℝ A, -τ ≤ x := by
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using
      algebraMap_le_iff_le_spectrum (r := -τ) hA.isSelfAdjoint
  have upperBound :
      A ≤ τ • (1 : Matrix ι ι 𝕜) ↔ ∀ x ∈ spectrum ℝ A, x ≤ τ := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      le_algebraMap_iff_spectrum_le (r := τ) hA.isSelfAdjoint
  rw [lowerBound, upperBound]
  constructor
  · intro hτ
    have abs_le_bound : ∀ x ∈ spectrum ℝ A, |x| ≤ τ := by
      intro x hx
      rw [hA.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (Finite.le_ciSup (fun j : ι ↦ |hA.eigenvalues j|) i).trans
        (hA.toReal_spectralRadius_eq_iSup_abs_eigenvalues ▸ hτ)
    exact ⟨ENNReal.toReal_nonneg.trans hτ,
      fun x hx ↦ (abs_le.mp (abs_le_bound x hx)).1,
      fun x hx ↦ (abs_le.mp (abs_le_bound x hx)).2⟩
  · rintro ⟨hτ, lower, upper⟩
    have radius_le : spectralRadius ℝ A ≤ ENNReal.ofReal τ := by
      rw [spectralRadius_eq_of_unital]
      refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
      change ‖x‖ₑ ≤ ENNReal.ofReal τ
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨lower x hx, upper x hx⟩)
    have radius_ne_top : spectralRadius ℝ A ≠ ⊤ :=
      (radius_le.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal hτ] using
      (ENNReal.toReal_le_toReal radius_ne_top ENNReal.ofReal_ne_top).mpr radius_le

/-- If all indexed eigenvalues of a real Hermitian matrix lie in a closed interval,
its differences from the lower and upper scalar matrices are positive semidefinite
in the corresponding order. -/
theorem scalarBounds_of_eigenvalues_mem_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : R.IsHermitian) {lambdaMin lambdaMax : ℝ}
    (hBounds : ∀ i : ι, hR.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax) :
    (R - lambdaMin • (1 : Matrix ι ι ℝ)).PosSemidef ∧
      (lambdaMax • (1 : Matrix ι ι ℝ) - R).PosSemidef := by
  have hSpec (x : ℝ) (hx : x ∈ spectrum ℝ R) : x ∈ Set.Icc lambdaMin lambdaMax := by
    rw [hR.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hBounds i
  constructor
  · simpa only [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using
      (algebraMap_le_iff_le_spectrum hR.isSelfAdjoint).2 (fun x hx ↦ (hSpec x hx).1)
  · simpa only [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using
      (le_algebraMap_iff_spectrum_le hR.isSelfAdjoint).2 (fun x hx ↦ (hSpec x hx).2)

/-- Scalar semidefinite bounds on a real Hermitian matrix enclose each indexed
eigenvalue in the closed interval between the two scalar bounds. -/
theorem eigenvalue_mem_Icc_of_scalarBounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {lambdaMin lambdaMax : ℝ}
    (hLower : (A - lambdaMin • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hUpper : (lambdaMax • (1 : Matrix ι ι ℝ) - A).PosSemidef) (i : ι) :
    hA.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax := by
  have hLower' : algebraMap ℝ (Matrix ι ι ℝ) lambdaMin ≤ A := by
    simpa only [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using hLower
  have hUpper' : A ≤ algebraMap ℝ (Matrix ι ι ℝ) lambdaMax := by
    simpa only [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using hUpper
  have hi := hA.eigenvalues_mem_spectrum_real i
  exact ⟨(algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).1 hLower' _ hi,
    (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).1 hUpper' _ hi⟩

end Matrix.IsHermitian

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- The admissible semidefinite bounds for a real symmetric matrix `X` are the nonnegative
scalars `τ` for which both `τ I - X` and `τ I + X` are in the positive semidefinite cone. -/
@[expose] def semidefiniteBounds
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Set ℝ :=
  let I : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨1, mem_iff_isSymm.mpr Matrix.isSymm_one⟩
  {τ : ℝ | 0 ≤ τ ∧ τ • I - X ∈ 𝕊^n₊ ∧ τ • I + X ∈ 𝕊^n₊}

/-- A scalar belongs to the semidefinite bound set for `X` exactly when it is nonnegative
and the underlying matrix satisfies `-τ I ≤ X ≤ τ I` in semidefinite order. -/
theorem mem_semidefiniteBounds_iff
    {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} {τ : ℝ} :
    τ ∈ semidefiniteBounds X ↔
      0 ≤ τ ∧ -(τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ X.val ∧
        X.val ≤ τ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [semidefiniteBounds, Set.mem_ofPred_eq, mem_positiveSemidefiniteCone_iff,
    Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Matrix.le_iff, sub_neg_eq_add]
  rw [add_comm X.val]
  exact and_congr_right fun _ ↦ and_comm

/-- The real spectral radius of a symmetric matrix is an admissible semidefinite bound,
so both `ρ(X) I - X` and `ρ(X) I + X` belong to the positive semidefinite cone. -/
theorem spectralRadius_mem_semidefiniteBounds
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (spectralRadius ℝ X.val).toReal ∈ semidefiniteBounds X := by
  have hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  exact mem_semidefiniteBounds_iff.mpr
    (hX.toReal_spectralRadius_le_iff_order_bounds.mp le_rfl)

/-- An admissible semidefinite bound dominates the absolute value of every Hermitian
eigenvalue coordinate of the underlying real symmetric matrix. -/
theorem abs_eigenvalue_le_of_mem_semidefiniteBounds
    {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} {τ : ℝ}
    (hτ : τ ∈ semidefiniteBounds X) (i : Fin n) :
    |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| ≤ τ := by
  have hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  obtain ⟨_, lower, upper⟩ := mem_semidefiniteBounds_iff.mp hτ
  have lower' : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (-τ) ≤ X.val := by
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using lower
  have upper' : X.val ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) τ := by
    simpa only [Algebra.algebraMap_eq_smul_one] using upper
  have hi := hX.eigenvalues_mem_spectrum_real i
  exact abs_le.mpr ⟨(algebraMap_le_iff_le_spectrum hX.isSelfAdjoint).mp lower' _ hi,
    (le_algebraMap_iff_spectrum_le hX.isSelfAdjoint).mp upper' _ hi⟩

/-- Every admissible semidefinite bound for a real symmetric matrix is at least
its real spectral radius. -/
theorem spectralRadius_le_of_mem_semidefiniteBounds
    {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} {τ : ℝ}
    (hτ : τ ∈ semidefiniteBounds X) : (spectralRadius ℝ X.val).toReal ≤ τ := by
  have hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  exact hX.toReal_spectralRadius_le_iff_order_bounds.mpr (mem_semidefiniteBounds_iff.mp hτ)

/-- The real spectral radius of a symmetric matrix is the least nonnegative scalar `τ`
such that `τ I - X` and `τ I + X` belong to the positive semidefinite cone. This includes
dimension zero, where the nonnegativity condition gives the least bound of zero. -/
theorem isLeast_spectralRadius_semidefiniteBounds
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsLeast (semidefiniteBounds X) (spectralRadius ℝ X.val).toReal :=
  ⟨spectralRadius_mem_semidefiniteBounds X, fun _ hτ ↦
    spectralRadius_le_of_mem_semidefiniteBounds hτ⟩

end RealSymmetricMatrixSpace
