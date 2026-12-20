/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Real Householder matrices

This file gives the matrices of hyperplane reflections in standard Euclidean
coordinates, with symmetry, orthogonality, and coordinate conversion laws.
-/

@[expose] public section

namespace MatDecompFormal.Instances

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Householder matrix for the normal `u` is the transpose of the
change-of-basis matrix from the standard basis to its reflection across `(ℝ ∙ u)ᗮ`. -/
noncomputable def householderMatrix
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix
    ((EuclideanSpace.basisFun ι ℝ).map ((ℝ ∙ u)ᗮ).reflection))ᵀ

/-- A real matrix is a Householder matrix if it is the reflector matrix for some normal. -/
def IsHouseholderMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Prop :=
  ∃ u : EuclideanSpace ℝ ι, Q = householderMatrix ι u

/-- The transpose of the Householder matrix is the standard-coordinate matrix of
the linear reflection across `(ℝ ∙ u)ᗮ`. -/
lemma householderMatrix_transpose_eq_reflectionToMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) :
    (householderMatrix ι u)ᵀ =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis
        (((ℝ ∙ u)ᗮ).reflection.toLinearMap) := by
  ext i j
  simp [householderMatrix, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]

/-- The standard-coordinate matrix of the reflection across `(ℝ ∙ u)ᗮ` is symmetric. -/
lemma reflectionToMatrix_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) :
    (LinearMap.toMatrix
      (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis
      (((ℝ ∙ u)ᗮ).reflection.toLinearMap))ᵀ =
    LinearMap.toMatrix
      (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis
      (((ℝ ∙ u)ᗮ).reflection.toLinearMap) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := ((ℝ ∙ u)ᗮ).reflection.toLinearMap
  have hs : f.IsSymmetric := by
    intro x y
    simpa [f, Submodule.reflection_symm] using (((ℝ ∙ u)ᗮ).reflection.inner_map_eq_flip x y)
  have hmat :=
    LinearMap.toMatrix_adjoint
      (v₁ := EuclideanSpace.basisFun ι ℝ)
      (v₂ := EuclideanSpace.basisFun ι ℝ)
      f
  rw [hs.adjoint_eq] at hmat
  simpa [f] using hmat.symm

/-- A Householder matrix is equal to its transpose. -/
lemma householderMatrix_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) :
    (householderMatrix ι u)ᵀ = householderMatrix ι u := by
  have h1 := householderMatrix_transpose_eq_reflectionToMatrix u
  have h2 := reflectionToMatrix_transpose u
  have h3 :
      householderMatrix ι u =
        (LinearMap.toMatrix
          (EuclideanSpace.basisFun ι ℝ).toBasis
          (EuclideanSpace.basisFun ι ℝ).toBasis
          (((ℝ ∙ u)ᗮ).reflection.toLinearMap))ᵀ := by
    simpa using congrArg Matrix.transpose h1
  calc
    (householderMatrix ι u)ᵀ =
        LinearMap.toMatrix
          (EuclideanSpace.basisFun ι ℝ).toBasis
          (EuclideanSpace.basisFun ι ℝ).toBasis
          (((ℝ ∙ u)ᗮ).reflection.toLinearMap) := h1
    _ =
        (LinearMap.toMatrix
          (EuclideanSpace.basisFun ι ℝ).toBasis
          (EuclideanSpace.basisFun ι ℝ).toBasis
          (((ℝ ∙ u)ᗮ).reflection.toLinearMap))ᵀ := by
            symm
            exact reflectionToMatrix_transpose u
    _ = householderMatrix ι u := by simpa using h3.symm

/-- The transpose of a Householder matrix is a Householder matrix with the same normal. -/
lemma isHouseholderMatrix_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : IsHouseholderMatrix Q) :
    IsHouseholderMatrix Qᵀ := by
  rcases hQ with ⟨u, rfl⟩
  refine ⟨u, ?_⟩
  exact householderMatrix_transpose u

/-- The Householder matrix for any normal belongs to the real orthogonal group. -/
theorem householderMatrix_mem_orthogonalGroup
    (ι : Type*) [Fintype ι] [DecidableEq ι] (u : EuclideanSpace ℝ ι) :
    householderMatrix ι u ∈ Matrix.orthogonalGroup ι ℝ := by
  let b := EuclideanSpace.basisFun ι ℝ
  have h := b.toMatrix_orthonormalBasis_mem_orthogonal (b.map (((ℝ ∙ u)ᗮ).reflection))
  apply (Matrix.mem_orthogonalGroup_iff ι ℝ).2
  simpa only [householderMatrix, Matrix.transpose_transpose, b] using
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 h

/-- The matrix of a real Euclidean isometry equivalence in the standard orthonormal basis. -/
noncomputable def householderStdMatrix
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis
    φ.toLinearMap

/-- The standard-coordinate matrix of the reflection across `(ℝ ∙ u)ᗮ` is
the Householder matrix for `u`. -/
@[simp] lemma householderStdMatrix_reflection
    (u : EuclideanSpace ℝ ι) :
    householderStdMatrix ι (((ℝ ∙ u)ᗮ).reflection) = householderMatrix ι u := by
  calc
    householderStdMatrix ι (((ℝ ∙ u)ᗮ).reflection) = (householderMatrix ι u)ᵀ := by
      symm
      exact householderMatrix_transpose_eq_reflectionToMatrix u
    _ = householderMatrix ι u := householderMatrix_transpose u

/-- Multiplication of Euclidean isometry equivalences becomes matrix multiplication
in standard coordinates. -/
@[simp] lemma householderStdMatrix_mul
    (φ ψ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    householderStdMatrix ι (φ * ψ) =
      householderStdMatrix ι φ * householderStdMatrix ι ψ := by
  simpa [householderStdMatrix, LinearIsometryEquiv.mul_def] using
    (LinearMap.toMatrix_comp
      ((EuclideanSpace.basisFun ι ℝ).toBasis)
      ((EuclideanSpace.basisFun ι ℝ).toBasis)
      ((EuclideanSpace.basisFun ι ℝ).toBasis)
      φ.toLinearMap ψ.toLinearMap)

/-- Taking standard-coordinate matrices sends an ordered list product of Euclidean
isometry equivalences to the product of their matrices. -/
lemma householderStdMatrix_prod
    (l : List (EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)) :
    householderStdMatrix ι l.prod = ((l.map (householderStdMatrix ι)).prod) := by
  induction l with
  | nil =>
      ext i j
      simp [householderStdMatrix, LinearMap.toMatrix_apply, Matrix.one_apply]
  | cons φ l ih =>
      simp [householderStdMatrix_mul, ih]

end MatDecompFormal.Instances
