/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import ReasLib.LinearAlgebra.Matrix.Unitary

/-!
# Orthonormal basis matrices

The columns of an orthonormal basis form a unitary matrix in Euclidean coordinates.
Its coordinate action gives diagonal conjugation in an orthonormal eigenbasis.
-/

public section

/-- Extend a unit vector `v` in a finite Euclidean coordinate space over an
`RCLike` field to an orthonormal basis with `v` at the designated coordinate `j`. -/
noncomputable def EuclideanSpace.orthonormalBasisWithVector
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (j : ι) (v : EuclideanSpace 𝕜 ι) (hv : ‖v‖ = 1) :
    { b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι) // b j = v } := by
  classical
  have h : Orthonormal 𝕜 (({j} : Set ι).domRestrict (fun _ => v)) :=
    (@orthonormal_subsingleton_iff _ _ _ _ _ ({j} : Set ι)
      Set.subsingleton_singleton.coe_sort _).2 (fun _ => hv)
  have extension := h.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι))
  exact ⟨Classical.choose extension, Classical.choose_spec extension j (by simp)⟩

namespace MatDecompFormal.Instances

open Matrix
open scoped InnerProductSpace

/-- Matrix whose columns are the coordinates of an orthonormal basis of
`EuclideanSpace 𝕜 ι` over an `RCLike` field. -/
@[expose] noncomputable def matrixOfOrthonormalBasis
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) :
    Matrix ι ι 𝕜 :=
  (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix b.toBasis

/-- The matrix of an orthonormal basis in Euclidean coordinates is unitary. -/
lemma matrixOfOrthonormalBasis_unitary
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) :
    IsUnitaryMatrix (matrixOfOrthonormalBasis b) := by
  constructor
  · exact (EuclideanSpace.basisFun ι 𝕜).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact (EuclideanSpace.basisFun ι 𝕜).toMatrix_orthonormalBasis_self_mul_conjTranspose b

/-- Column `j` is the coordinate vector of the basis vector `b j`. -/
@[simp] lemma matrixOfOrthonormalBasis_col
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (j : ι) :
    Matrix.col (matrixOfOrthonormalBasis b) j = ⇑(b j) := rfl

/-- Entry `(i, j)` of the basis matrix is coordinate `i` of `b j`. -/
@[simp] lemma matrixOfOrthonormalBasis_apply
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (i j : ι) :
    matrixOfOrthonormalBasis b i j = ⇑(b j) i := rfl

/-- The conjugate dot product of two orthonormal basis vectors is the Kronecker delta. -/
lemma star_dotProduct_orthonormalBasis_apply
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (i j : ι) :
    star ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← OrthonormalBasis.inner_eq_ite b i j]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact (dotProduct_comm _ _).symm

/-- The conjugate dot product of `u` with `A *ᵥ v` expands as a sum over rows and columns. -/
lemma star_dotProduct_mulVec_eq_entry
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (u : m → 𝕜) (v : n → 𝕜) :
    star u ⬝ᵥ (A *ᵥ v) = ∑ x, (star u x) * ∑ y, A x y * v y := by
  rfl

/-- Entry `(i, j)` of a rectangular matrix in orthonormal bases `b` and `c` is the
conjugate dot product of `b i` with the image of `c j`. -/
lemma matrixOfOrthonormalBasis_mul_entry
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜)
    (b : OrthonormalBasis m 𝕜 (EuclideanSpace 𝕜 m))
    (c : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (i : m) (j : n) :
    ((matrixOfOrthonormalBasis b)ᴴ * A * matrixOfOrthonormalBasis c) i j =
      star ⇑(b i) ⬝ᵥ (A *ᵥ ⇑(c j)) := by
  rw [star_dotProduct_mulVec_eq_entry]
  simp [Matrix.mul_apply, Matrix.conjTranspose, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Coordinate `i` of the adjoint basis matrix applied to `v` is the complex
inner product of `b i` with `v`. -/
lemma conjTranspose_matrixOfOrthonormalBasis_mulVec_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (v : EuclideanSpace ℂ ι) (i : ι) :
    ((matrixOfOrthonormalBasis b)ᴴ *ᵥ v.ofLp) i = ⟪b i, v⟫_ℂ := by
  simp [matrixOfOrthonormalBasis, Matrix.mulVec, Matrix.conjTranspose_apply,
    Module.Basis.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm]
  rfl

/-- The basis matrix sends the `j`th standard coordinate vector to `b j`. -/
lemma matrixOfOrthonormalBasis_mulVec_single
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j : ι) :
    (matrixOfOrthonormalBasis b) *ᵥ (Pi.single j (1 : ℂ) : ι → ℂ) = ⇑(b j) := by
  simp_rw [mulVec_single_one, matrixOfOrthonormalBasis_col]

/-- The adjoint of the basis matrix sends `b j` to the `j`th standard coordinate vector. -/
lemma conjTranspose_matrixOfOrthonormalBasis_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j : ι) :
    (matrixOfOrthonormalBasis b)ᴴ *ᵥ ⇑(b j) =
      (Pi.single j (1 : ℂ) : ι → ℂ) := by
  calc
    (matrixOfOrthonormalBasis b)ᴴ *ᵥ ⇑(b j)
        = (matrixOfOrthonormalBasis b)ᴴ *ᵥ
            ((matrixOfOrthonormalBasis b) *ᵥ (Pi.single j (1 : ℂ) : ι → ℂ)) := by
      rw [matrixOfOrthonormalBasis_mulVec_single]
    _ = ((matrixOfOrthonormalBasis b)ᴴ * (matrixOfOrthonormalBasis b)) *ᵥ
          (Pi.single j (1 : ℂ) : ι → ℂ) := by
      rw [Matrix.mulVec_mulVec]
    _ = (Pi.single j (1 : ℂ) : ι → ℂ) := by
      rw [(matrixOfOrthonormalBasis_unitary b).1, Matrix.one_mulVec]

/-- Conjugating by an orthonormal eigenbasis sends the `j`th standard coordinate vector
to itself scaled by the corresponding eigenvalue. -/
lemma conjugated_mulVec_single_of_eigenbasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (lam : ι → ℂ)
    (heig : ∀ j, M *ᵥ ⇑(b j) = (lam j : ℂ) • ⇑(b j)) (j : ι) :
    ((matrixOfOrthonormalBasis b)ᴴ * M * (matrixOfOrthonormalBasis b)) *ᵥ
        (Pi.single j (1 : ℂ) : ι → ℂ) =
      (lam j : ℂ) • (Pi.single j (1 : ℂ) : ι → ℂ) := by
  calc
    ((matrixOfOrthonormalBasis b)ᴴ * M * (matrixOfOrthonormalBasis b)) *ᵥ
        (Pi.single j (1 : ℂ) : ι → ℂ)
        = ((matrixOfOrthonormalBasis b)ᴴ * M) *ᵥ
            ((matrixOfOrthonormalBasis b) *ᵥ (Pi.single j (1 : ℂ) : ι → ℂ)) := by
      exact
        (Matrix.mulVec_mulVec
          (Pi.single j (1 : ℂ) : ι → ℂ)
          ((matrixOfOrthonormalBasis b)ᴴ * M)
          (matrixOfOrthonormalBasis b)).symm
    _ = (matrixOfOrthonormalBasis b)ᴴ *ᵥ
          (M *ᵥ ((matrixOfOrthonormalBasis b) *ᵥ (Pi.single j (1 : ℂ) : ι → ℂ))) := by
      exact
        (Matrix.mulVec_mulVec
          ((matrixOfOrthonormalBasis b) *ᵥ (Pi.single j (1 : ℂ) : ι → ℂ))
          (matrixOfOrthonormalBasis b)ᴴ M).symm
    _ = (matrixOfOrthonormalBasis b)ᴴ *ᵥ (M *ᵥ ⇑(b j)) := by
      rw [matrixOfOrthonormalBasis_mulVec_single]
    _ = (matrixOfOrthonormalBasis b)ᴴ *ᵥ ((lam j : ℂ) • ⇑(b j)) := by
      rw [heig j]
    _ = (lam j : ℂ) • ((matrixOfOrthonormalBasis b)ᴴ *ᵥ ⇑(b j)) := by
      rw [mulVec_smul]
    _ = (lam j : ℂ) • (Pi.single j (1 : ℂ) : ι → ℂ) := by
      rw [conjTranspose_matrixOfOrthonormalBasis_mulVec]

/-- Conjugating a matrix by an orthonormal eigenbasis makes it diagonal. -/
lemma isDiag_conjugated_of_eigenbasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (lam : ι → ℂ)
    (heig : ∀ j, M *ᵥ ⇑(b j) = (lam j : ℂ) • ⇑(b j)) :
    ((matrixOfOrthonormalBasis b)ᴴ * M * (matrixOfOrthonormalBasis b)).IsDiag := by
  intro i j hij
  have hvec := conjugated_mulVec_single_of_eigenbasis M b lam heig j
  have hentry := congrFun hvec i
  simpa [Matrix.mulVec_single, Pi.single_apply, hij] using hentry

/-- An eigenvector equation for the Euclidean linear map of a matrix gives the same
eigenvector equation in matrix-vector coordinates. -/
lemma mulVec_of_toEuclideanLin_eigen
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (lam : ℂ)
    (h : Matrix.toEuclideanLin M v = lam • v) :
    M *ᵥ ⇑v = lam • ⇑v := by
  have h' := congrArg (fun x : EuclideanSpace ℂ ι => (x : ι → ℂ)) h
  simpa [Matrix.toLpLin_apply] using h'

end MatDecompFormal.Instances
