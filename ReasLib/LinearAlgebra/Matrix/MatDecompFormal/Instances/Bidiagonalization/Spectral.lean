/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.Analysis.Matrix.OrthonormalBasis
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Bidiagonalization.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Spectral

/-!
# Spectral bidiagonalization

The complex SVD head construction and the real right Gram eigensystem supply
one-step oracles for rectangular descent. The real Householder trace records the
actual first step on nonempty axes and the existence of a final decomposition.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- On nonempty finite ordered axes, the SVD block-ready oracle supplies the same
unitary factors with vanishing off-diagonal head blocks for bidiagonalization. -/
noncomputable def bidiagonalizationStepOracleOfSVDBlockReady
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (oracle : SVDBlockReadyOracle m n) :
    BidiagonalizationStepOracle ℂ m n where
  U := oracle.U
  V := oracle.V
  unitary_U := oracle.unitary_U
  unitary_V := oracle.unitary_V
  ready := by
    intro A
    rcases oracle.blockReady A with ⟨_σ, _hσ, _h11, h12, h21⟩
    exact ⟨by
      intro i
      exact congrFun (congrFun h21 i) (),
      by
        intro j
        exact congrFun (congrFun h12 ()) j⟩

/-- The SVD head singular vectors give a complex bidiagonalization step on nonempty
finite ordered axes. -/
noncomputable def bidiagonalizationStepOracle
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    BidiagonalizationStepOracle ℂ m n :=
  bidiagonalizationStepOracleOfSVDBlockReady
    (svdBlockReadyOracleOfHeadSingularVectorData m n
      (svdHeadSingularVectorDataOfHeadBasisData m n (svdHeadBasisData m n)))

/-- Every complex matrix on finite ordered axes has a unitary upper bidiagonal
factorization, by rectangular descent using the spectral SVD head step. -/
theorem exists_unitary_bidiagonalization
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasUnitaryBidiagonalization A := by
  exact exists_unitary_bidiagonalization_oracle
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        bidiagonalizationStepOracle (m := p) (n := q))
    A

section RealSpectral

variable {m n : Type u} [Fintype m] [Fintype n]

omit [Fintype n] in
/-- Real right Gram matrix for the block-ready bidiagonalization step. -/
noncomputable def realBidiagonalizationRightGram (A : Matrix m n ℝ) : Matrix n n ℝ :=
  Aᴴ * A

/-- Eigenvalues of the real right Gram matrix. -/
noncomputable def realBidiagonalizationRightEigenvalue [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) : ℝ :=
  (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j

/-- Real singular values from the right Gram matrix. -/
noncomputable def realBidiagonalizationSingularValue [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) : ℝ :=
  Real.sqrt (realBidiagonalizationRightEigenvalue A j)

/-- Each singular value defined as a square root of a right Gram eigenvalue is nonnegative. -/
lemma realBidiagonalizationSingularValue_nonneg [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) :
    0 ≤ realBidiagonalizationSingularValue A j := by
  exact Real.sqrt_nonneg _

/-- Right real singular-vector basis for the one-step oracle. -/
noncomputable def realBidiagonalizationRightBasis [DecidableEq n]
    (A : Matrix m n ℝ) :
    OrthonormalBasis n ℝ (EuclideanSpace ℝ n) :=
  (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis

/-- The right Gram matrix acts on each vector of its chosen basis by the matching eigenvalue. -/
lemma realBidiagonalizationRightGram_mulVec_rightBasis [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) :
    (realBidiagonalizationRightGram A) *ᵥ ⇑(realBidiagonalizationRightBasis A j) =
      realBidiagonalizationRightEigenvalue A j •
        ⇑(realBidiagonalizationRightBasis A j) := by
  exact (Matrix.isHermitian_conjTranspose_mul_self A).mulVec_eigenvectorBasis j

/-- The dot product of `A *ᵥ v` and `A *ᵥ w` equals the dot product of `v` with
the right Gram matrix applied to `w`. -/
lemma real_image_dotProduct_image_eq_gram
    (A : Matrix m n ℝ) (v w : n → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ w) =
      v ⬝ᵥ ((realBidiagonalizationRightGram A) *ᵥ w) := by
  calc
    (A *ᵥ v) ⬝ᵥ (A *ᵥ w)
        = ((A *ᵥ v) ᵥ* A) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec]
    _ = ((v ᵥ* Aᴴ) ᵥ* A) ⬝ᵥ w := by
      have h : A *ᵥ v = v ᵥ* Aᴴ := by
        simpa using (Matrix.vecMul_conjTranspose A v).symm
      rw [h]
    _ = (v ᵥ* (Aᴴ * A)) ⬝ᵥ w := by
      rw [Matrix.vecMul_vecMul]
    _ = v ⬝ᵥ ((realBidiagonalizationRightGram A) *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec]
      simp [realBidiagonalizationRightGram]

/-- The dot product of two right basis images is the eigenvalue at `j` times the dot
product of the basis vectors at `i` and `j`. -/
lemma realBidiagonalizationRightBasis_image_dotProduct_image [DecidableEq n]
    (A : Matrix m n ℝ) (i j : n) :
    (A *ᵥ ⇑(realBidiagonalizationRightBasis A i)) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) =
      realBidiagonalizationRightEigenvalue A j *
        (⇑(realBidiagonalizationRightBasis A i) ⬝ᵥ
          ⇑(realBidiagonalizationRightBasis A j)) := by
  rw [real_image_dotProduct_image_eq_gram]
  rw [realBidiagonalizationRightGram_mulVec_rightBasis]
  simp [dotProduct_smul]

/-- The dot product of two vectors in the real right Gram eigenbasis is the Kronecker delta. -/
lemma realBidiagonalizationRightBasis_dotProduct [DecidableEq n]
    (A : Matrix m n ℝ) (i j : n) :
    ⇑(realBidiagonalizationRightBasis A i) ⬝ᵥ
        ⇑(realBidiagonalizationRightBasis A j) =
      if i = j then 1 else 0 := by
  simpa only [star_trivial] using
    star_dotProduct_orthonormalBasis_apply (realBidiagonalizationRightBasis A) i j

/-- The images under `A` of right Gram basis vectors at distinct indices are orthogonal. -/
lemma realBidiagonalizationRightBasis_image_dotProduct_image_of_ne [DecidableEq n]
    (A : Matrix m n ℝ) {i j : n} (hij : i ≠ j) :
    (A *ᵥ ⇑(realBidiagonalizationRightBasis A i)) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) = 0 := by
  rw [realBidiagonalizationRightBasis_image_dotProduct_image]
  simp [realBidiagonalizationRightBasis_dotProduct, hij]

/-- The squared Euclidean length of the right basis image at `j` is the matching Gram eigenvalue. -/
lemma realBidiagonalizationRightBasis_image_dotProduct_image_self [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) :
    (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) =
      realBidiagonalizationRightEigenvalue A j := by
  rw [realBidiagonalizationRightBasis_image_dotProduct_image]
  simp [realBidiagonalizationRightBasis_dotProduct]

/-- The square of the indexed real singular value is the matching right Gram eigenvalue. -/
lemma realBidiagonalizationSingularValue_sq [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) :
    (realBidiagonalizationSingularValue A j) ^ 2 =
      realBidiagonalizationRightEigenvalue A j := by
  exact Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j)

/-- A right Gram basis vector with positive eigenvalue has nonzero image under `A`. -/
lemma realBidiagonalizationRightBasis_image_ne_zero_of_pos_eigenvalue [DecidableEq n]
    (A : Matrix m n ℝ) (j : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A j) :
    A *ᵥ ⇑(realBidiagonalizationRightBasis A j) ≠ 0 := by
  intro hzero
  have hdot :
      (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) ⬝ᵥ
          (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) = 0 := by
    simp [hzero]
  have hzero_eigen : realBidiagonalizationRightEigenvalue A j = 0 := by
    rw [← realBidiagonalizationRightBasis_image_dotProduct_image_self A j]
    exact hdot
  exact hpos.ne' hzero_eigen

/-- The left head vector is the image under `A` of the right Gram basis vector at `j`,
scaled by the inverse singular value at `j`. -/
noncomputable def realBidiagonalizationLeftHeadVectorOfPositive [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 ((realBidiagonalizationSingularValue A j)⁻¹ •
    (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)))

/-- In Euclidean coordinates, the left head vector is the right basis image scaled by
the inverse singular value. -/
lemma realBidiagonalizationLeftHeadVectorOfPositive_apply [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) :
    ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) =
      (realBidiagonalizationSingularValue A j)⁻¹ •
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) := by
  rfl

/-- The scaled left head vector has squared Euclidean length one if its Gram eigenvalue is positive. -/
lemma realBidiagonalizationLeftHeadVectorOfPositive_dotProduct_self [DecidableEq n]
    (A : Matrix m n ℝ) (j : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A j) :
    ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) ⬝ᵥ
        ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) = 1 := by
  let σ : ℝ := realBidiagonalizationSingularValue A j
  let x : m → ℝ := A *ᵥ ⇑(realBidiagonalizationRightBasis A j)
  have hσpos : 0 < σ := by
    dsimp [σ, realBidiagonalizationSingularValue]
    exact Real.sqrt_pos.2 hpos
  have hσ_ne : σ ≠ 0 := hσpos.ne'
  have hx : x ⬝ᵥ x = σ * σ := by
    dsimp [x, σ]
    rw [realBidiagonalizationRightBasis_image_dotProduct_image_self]
    rw [← realBidiagonalizationSingularValue_sq]
    ring
  calc
    ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) ⬝ᵥ
        ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j)
        = (σ⁻¹ • x) ⬝ᵥ (σ⁻¹ • x) := by
      rfl
    _ = σ⁻¹ * (σ⁻¹ * (x ⬝ᵥ x)) := by
      simp [smul_eq_mul]
    _ = 1 := by
      rw [hx]
      field_simp [hσ_ne]

/-- At a positive Gram eigenvalue, the right basis image is the singular value times
the corresponding left head vector. -/
lemma realBidiagonalizationRightBasis_image_eq_singularValue_smul_leftHead [DecidableEq n]
    (A : Matrix m n ℝ) (j : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A j) :
    A *ᵥ ⇑(realBidiagonalizationRightBasis A j) =
      realBidiagonalizationSingularValue A j •
        ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) := by
  let σ : ℝ := realBidiagonalizationSingularValue A j
  let x : m → ℝ := A *ᵥ ⇑(realBidiagonalizationRightBasis A j)
  have hσpos : 0 < σ := by
    dsimp [σ, realBidiagonalizationSingularValue]
    exact Real.sqrt_pos.2 hpos
  have hσ_ne : σ ≠ 0 := hσpos.ne'
  calc
    A *ᵥ ⇑(realBidiagonalizationRightBasis A j) = x := rfl
    _ = σ • (σ⁻¹ • x) := by
      ext i
      simp [hσ_ne, smul_eq_mul]
    _ = realBidiagonalizationSingularValue A j •
          ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) := by
      rfl

/-- The scaled left head vector at `i` is orthogonal to the right basis image at any distinct index `j`. -/
lemma realBidiagonalizationLeftHeadVectorOfPositive_head_row_zero [DecidableEq n]
    (A : Matrix m n ℝ) (i j : n) (hij : i ≠ j) :
    ⇑(realBidiagonalizationLeftHeadVectorOfPositive A i) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) = 0 := by
  let σ : ℝ := realBidiagonalizationSingularValue A i
  let xi : m → ℝ := A *ᵥ ⇑(realBidiagonalizationRightBasis A i)
  calc
    ⇑(realBidiagonalizationLeftHeadVectorOfPositive A i) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j))
        = σ⁻¹ * (xi ⬝ᵥ (A *ᵥ ⇑(realBidiagonalizationRightBasis A j))) := by
      simp [realBidiagonalizationLeftHeadVectorOfPositive, xi, σ, smul_eq_mul]
    _ = 0 := by
      rw [realBidiagonalizationRightBasis_image_dotProduct_image_of_ne A hij]
      simp

/-- At a positive Gram eigenvalue, the dot product of the left head vector with its
matching right basis image equals the singular value. -/
lemma realBidiagonalizationLeftHeadVectorOfPositive_head_entry [DecidableEq n]
    (A : Matrix m n ℝ) (j : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A j) :
    ⇑(realBidiagonalizationLeftHeadVectorOfPositive A j) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A j)) =
      realBidiagonalizationSingularValue A j := by
  rw [realBidiagonalizationRightBasis_image_eq_singularValue_smul_leftHead A j hpos]
  rw [dotProduct_smul]
  rw [realBidiagonalizationLeftHeadVectorOfPositive_dotProduct_self A j hpos]
  simp

/-- If a left orthonormal basis contains the left head vector for a positive Gram eigenvalue,
its other vectors are orthogonal to the matching right basis image. -/
lemma realBidiagonalizationLeftBasis_head_col_zero_of_head_eq_positive
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (leftHead : m) (rightHead : n)
    (b : OrthonormalBasis m ℝ (EuclideanSpace ℝ m))
    (hhead : b leftHead = realBidiagonalizationLeftHeadVectorOfPositive A rightHead)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A rightHead)
    (i : m) (hi : i ≠ leftHead) :
    ⇑(b i) ⬝ᵥ (A *ᵥ ⇑(realBidiagonalizationRightBasis A rightHead)) = 0 := by
  calc
    ⇑(b i) ⬝ᵥ (A *ᵥ ⇑(realBidiagonalizationRightBasis A rightHead))
        = ⇑(b i) ⬝ᵥ
            (realBidiagonalizationSingularValue A rightHead •
              ⇑(realBidiagonalizationLeftHeadVectorOfPositive A rightHead)) := by
      rw [realBidiagonalizationRightBasis_image_eq_singularValue_smul_leftHead
        A rightHead hpos]
    _ = realBidiagonalizationSingularValue A rightHead *
          (⇑(b i) ⬝ᵥ
            ⇑(realBidiagonalizationLeftHeadVectorOfPositive A rightHead)) := by
      simp
    _ = realBidiagonalizationSingularValue A rightHead *
          (⇑(b i) ⬝ᵥ ⇑(b leftHead)) := by
      rw [← hhead]
    _ = 0 := by
      have hdot : ⇑(b i) ⬝ᵥ ⇑(b leftHead) = 0 := by
        simpa only [star_trivial, ite_eq_right hi] using
          star_dotProduct_orthonormalBasis_apply b i leftHead
      rw [hdot, mul_zero]

/-- A positive Gram eigenvalue gives an orthonormal singleton family on `{leftHead}`
with the corresponding scaled left vector. -/
lemma realBidiagonalizationLeftHeadVectorOfPositive_singleton_orthonormal
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (leftHead : m) (rightHead : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A rightHead) :
    Orthonormal ℝ
      (({leftHead} : Set m).domRestrict
        (fun _ : m => realBidiagonalizationLeftHeadVectorOfPositive A rightHead)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
  rw [ite_eq_left hij]
  change
    inner ℝ (realBidiagonalizationLeftHeadVectorOfPositive A rightHead)
      (realBidiagonalizationLeftHeadVectorOfPositive A rightHead) = 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm]
  exact realBidiagonalizationLeftHeadVectorOfPositive_dotProduct_self A rightHead hpos

/-- For a positive right Gram eigenvalue, choose an orthonormal completion of the
corresponding scaled left vector at the designated index `leftHead`. -/
noncomputable def realBidiagonalizationLeftBasisOfPositive
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (leftHead : m) (rightHead : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A rightHead) :
    OrthonormalBasis m ℝ (EuclideanSpace ℝ m) :=
  Classical.choose
    (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℝ) (E := EuclideanSpace ℝ m) (ι := m)
      (by simp)
      (v := fun _ : m => realBidiagonalizationLeftHeadVectorOfPositive A rightHead)
      (s := {leftHead})
      (realBidiagonalizationLeftHeadVectorOfPositive_singleton_orthonormal
        A leftHead rightHead hpos))

/-- The chosen left basis for a positive Gram eigenvalue has the prescribed scaled vector at `leftHead`. -/
lemma realBidiagonalizationLeftBasisOfPositive_head
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (leftHead : m) (rightHead : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A rightHead) :
    realBidiagonalizationLeftBasisOfPositive A leftHead rightHead hpos leftHead =
      realBidiagonalizationLeftHeadVectorOfPositive A rightHead := by
  have hspec :=
    Classical.choose_spec
      (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (𝕜 := ℝ) (E := EuclideanSpace ℝ m) (ι := m)
        (by simp)
        (v := fun _ : m => realBidiagonalizationLeftHeadVectorOfPositive A rightHead)
        (s := {leftHead})
        (realBidiagonalizationLeftHeadVectorOfPositive_singleton_orthonormal
          A leftHead rightHead hpos))
  exact hspec leftHead (by simp)

/-- For a positive Gram eigenvalue, the chosen left basis vectors away from `leftHead`
are orthogonal to the matching right basis image. -/
lemma realBidiagonalizationLeftBasisOfPositive_head_col_zero
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (leftHead : m) (rightHead : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A rightHead)
    (i : m) (hi : i ≠ leftHead) :
    ⇑(realBidiagonalizationLeftBasisOfPositive A leftHead rightHead hpos i) ⬝ᵥ
        (A *ᵥ ⇑(realBidiagonalizationRightBasis A rightHead)) = 0 := by
  exact
    realBidiagonalizationLeftBasis_head_col_zero_of_head_eq_positive
      A leftHead rightHead
      (realBidiagonalizationLeftBasisOfPositive A leftHead rightHead hpos)
      (realBidiagonalizationLeftBasisOfPositive_head A leftHead rightHead hpos)
      hpos i hi

/-- Orthonormal bases on nonempty finite ordered axes with a nonnegative head coefficient
and vanishing off-diagonal head row and column entries. -/
structure RealBidiagonalizationHeadBasisWitness
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℝ) where
  leftBasis : OrthonormalBasis m ℝ (EuclideanSpace ℝ m)
  rightBasis : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)
  sigma : ℝ
  sigma_nonneg : 0 ≤ sigma
  head_image :
    A *ᵥ ⇑(rightBasis (headElem (α := n))) =
      sigma • ⇑(leftBasis (headElem (α := m)))
  head_entry :
    ⇑(leftBasis (headElem (α := m))) ⬝ᵥ
      (A *ᵥ ⇑(rightBasis (headElem (α := n)))) = sigma
  head_row_zero :
    ∀ j : n, j ≠ headElem (α := n) →
      ⇑(leftBasis (headElem (α := m))) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis j)) = 0
  head_col_zero :
    ∀ i : m, i ≠ headElem (α := m) →
      ⇑(leftBasis i) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis (headElem (α := n)))) = 0

/-- On nonempty finite ordered axes, a positive Gram eigenvalue supplies the head pair
by swapping its right index to the head and completing its scaled left image. -/
noncomputable def realBidiagonalizationHeadBasisWitnessOfPositiveIndex
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℝ) (k : n)
    (hpos : 0 < realBidiagonalizationRightEigenvalue A k) :
    RealBidiagonalizationHeadBasisWitness m n A where
  leftBasis :=
    realBidiagonalizationLeftBasisOfPositive A (headElem (α := m)) k hpos
  rightBasis :=
    (realBidiagonalizationRightBasis A).reindex (Equiv.swap (headElem (α := n)) k)
  sigma := realBidiagonalizationSingularValue A k
  sigma_nonneg := realBidiagonalizationSingularValue_nonneg A k
  head_image := by
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply, Equiv.swap_apply_left]
    rw [realBidiagonalizationRightBasis_image_eq_singularValue_smul_leftHead A k hpos]
    rw [← realBidiagonalizationLeftBasisOfPositive_head A (headElem (α := m)) k hpos]
  head_entry := by
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply, Equiv.swap_apply_left]
    have hhead_fun :
        ⇑(realBidiagonalizationLeftBasisOfPositive A (headElem (α := m)) k hpos
            (headElem (α := m))) =
          ⇑(realBidiagonalizationLeftHeadVectorOfPositive A k) :=
      congrArg (fun v : EuclideanSpace ℝ m => ⇑v)
        (realBidiagonalizationLeftBasisOfPositive_head A (headElem (α := m)) k hpos)
    rw [hhead_fun]
    exact realBidiagonalizationLeftHeadVectorOfPositive_head_entry A k hpos
  head_row_zero := by
    intro j hj
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply]
    have hhead_fun :
        ⇑(realBidiagonalizationLeftBasisOfPositive A (headElem (α := m)) k hpos
            (headElem (α := m))) =
          ⇑(realBidiagonalizationLeftHeadVectorOfPositive A k) :=
      congrArg (fun v : EuclideanSpace ℝ m => ⇑v)
        (realBidiagonalizationLeftBasisOfPositive_head A (headElem (α := m)) k hpos)
    rw [hhead_fun]
    exact realBidiagonalizationLeftHeadVectorOfPositive_head_row_zero A k
      (Equiv.swap (headElem (α := n)) k j)
      (Ne.symm (swap_apply_ne_right_of_ne_left (headElem (α := n)) k j hj))
  head_col_zero := by
    intro i hi
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply, Equiv.swap_apply_left]
    exact realBidiagonalizationLeftBasisOfPositive_head_col_zero A
      (headElem (α := m)) k hpos i hi

/-- A real matrix is zero if all eigenvalues of its right Gram matrix vanish. -/
lemma matrix_eq_zero_of_realBidiagonalizationRightEigenvalue_eq_zero
    {m n : Type u} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ)
    (hzero : ∀ j : n, realBidiagonalizationRightEigenvalue A j = 0) :
    A = 0 := by
  have hgram_zero : realBidiagonalizationRightGram A = 0 := by
    have heigs : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues = 0 := by
      ext j
      exact hzero j
    exact (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues_eq_zero_iff.mp heigs
  exact Matrix.conjTranspose_mul_self_eq_zero.mp
    (by simpa [realBidiagonalizationRightGram] using hgram_zero)

/-- On nonempty finite ordered axes, a zero matrix has a head witness with the coordinate
bases and head coefficient zero. -/
noncomputable def realBidiagonalizationHeadBasisWitnessOfZeroMatrix
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : A = 0) :
    RealBidiagonalizationHeadBasisWitness m n A where
  leftBasis := EuclideanSpace.basisFun m ℝ
  rightBasis := EuclideanSpace.basisFun n ℝ
  sigma := 0
  sigma_nonneg := le_rfl
  head_image := by
    rw [hA]
    ext i
    simp
  head_entry := by
    rw [hA]
    simp
  head_row_zero := by
    intro j hj
    rw [hA]
    simp
  head_col_zero := by
    intro i hi
    rw [hA]
    simp

/-- On nonempty finite ordered axes with all right Gram eigenvalues zero, the coordinate
bases and coefficient zero give a head witness. -/
noncomputable def realBidiagonalizationHeadBasisWitnessOfZeroEigenvalues
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℝ)
    (hzero : ∀ j : n, realBidiagonalizationRightEigenvalue A j = 0) :
    RealBidiagonalizationHeadBasisWitness m n A :=
  realBidiagonalizationHeadBasisWitnessOfZeroMatrix A
    (matrix_eq_zero_of_realBidiagonalizationRightEigenvalue_eq_zero A hzero)

/-- On nonempty finite ordered axes, choose a head witness from a positive Gram
eigenvalue when one exists and use the zero matrix witness otherwise. -/
noncomputable def realBidiagonalizationHeadBasisWitness
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℝ) :
    RealBidiagonalizationHeadBasisWitness m n A := by
  classical
  by_cases hpos_exists : ∃ k : n, 0 < realBidiagonalizationRightEigenvalue A k
  · let k := Classical.choose hpos_exists
    exact realBidiagonalizationHeadBasisWitnessOfPositiveIndex A k
      (Classical.choose_spec hpos_exists)
  · have hzero : ∀ j : n, realBidiagonalizationRightEigenvalue A j = 0 := by
      intro j
      have hnonneg : 0 ≤ realBidiagonalizationRightEigenvalue A j :=
        Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j
      have hnotpos : ¬ 0 < realBidiagonalizationRightEigenvalue A j := by
        intro hj
        exact hpos_exists ⟨j, hj⟩
      exact le_antisymm (not_lt.mp hnotpos) hnonneg
    exact realBidiagonalizationHeadBasisWitnessOfZeroEigenvalues A hzero

/-- The coordinate matrix of a real orthonormal basis is orthogonal. -/
lemma realMatrixOfOrthonormalBasis_orthogonal
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    IsOrthogonalMatrix (matrixOfOrthonormalBasis b) := by
  have hmem : matrixOfOrthonormalBasis b ∈ Matrix.orthogonalGroup ι ℝ :=
    (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  exact (Matrix.mem_orthogonalGroup_iff' (A := matrixOfOrthonormalBasis b)).1 hmem

/-- Entry `(i, j)` in the witness bases is the dot product of left basis vector `i`
with the image of right basis vector `j`. -/
lemma realBidiagonalizationHeadBasisWitness_entry
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    {A : Matrix m n ℝ} (w : RealBidiagonalizationHeadBasisWitness m n A)
    (i : m) (j : n) :
    ((matrixOfOrthonormalBasis w.leftBasis)ᴴ *
        A * (matrixOfOrthonormalBasis w.rightBasis)) i j =
      ⇑(w.leftBasis i) ⬝ᵥ (A *ᵥ ⇑(w.rightBasis j)) := by
  simpa only [star_trivial] using
    matrixOfOrthonormalBasis_mul_entry A w.leftBasis w.rightBasis i j

/-- On nonempty finite ordered axes, the real right Gram eigenbasis gives a
bidiagonalization step with orthogonal factors and vanishing off-diagonal head blocks. -/
noncomputable def realBidiagonalizationStepOracle
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    BidiagonalizationStepOracle ℝ m n where
  U := fun A => matrixOfOrthonormalBasis
    (realBidiagonalizationHeadBasisWitness A).leftBasis
  V := fun A => matrixOfOrthonormalBasis
    (realBidiagonalizationHeadBasisWitness A).rightBasis
  unitary_U := fun A =>
    matrixOfOrthonormalBasis_unitary (realBidiagonalizationHeadBasisWitness A).leftBasis
  unitary_V := fun A =>
    matrixOfOrthonormalBasis_unitary (realBidiagonalizationHeadBasisWitness A).rightBasis
  ready := by
    intro A
    let w := realBidiagonalizationHeadBasisWitness A
    constructor
    · intro i
      change
        ((matrixOfOrthonormalBasis w.leftBasis)ᴴ *
            A * (matrixOfOrthonormalBasis w.rightBasis))
          (i : m) (headElem (α := n)) = 0
      rw [realBidiagonalizationHeadBasisWitness_entry w]
      exact w.head_col_zero i i.2
    · intro j
      change
        ((matrixOfOrthonormalBasis w.leftBasis)ᴴ *
            A * (matrixOfOrthonormalBasis w.rightBasis))
          (headElem (α := m)) (j : n) = 0
      rw [realBidiagonalizationHeadBasisWitness_entry w]
      exact w.head_row_zero j j.2

/-- Every real matrix on finite ordered axes has an orthogonal upper bidiagonal
factorization, by rectangular descent using the right Gram spectral step. -/
theorem exists_orthogonal_bidiagonalization
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℝ) :
    HasOrthogonalBidiagonalization A := by
  exact exists_orthogonal_bidiagonalization_oracle
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        realBidiagonalizationStepOracle (m := p) (n := q))
    A

/-- A real orthogonal bidiagonalization together with the actual spectral oracle
factors on nonempty row and column types. These first-step factors are orthogonal
Householder products and transform the matrix to bidiagonalization-ready form. -/
structure RealHouseholderBidiagonalizationStepTrace
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℝ) : Prop where
  decomposition : HasOrthogonalBidiagonalization A
  firstStep :
    ∀ [Nonempty m] [Nonempty n],
      ∃ U : Matrix m m ℝ, ∃ V : Matrix n n ℝ,
        U = (realBidiagonalizationStepOracle (m := m) (n := n)).U A ∧
        V = (realBidiagonalizationStepOracle (m := m) (n := n)).V A ∧
        IsHouseholderProduct U ∧
        IsHouseholderProduct V ∧
        IsOrthogonalMatrix U ∧
        IsOrthogonalMatrix V ∧
        BidiagonalizationReady m n (Uᵀ * A * V)

/-- On nonempty axes, the first-step trace gives the two factors computed by the real
spectral oracle, certified as orthogonal Householder products that transform `A`
to bidiagonalization-ready form. -/
noncomputable def RealHouseholderBidiagonalizationStepTrace.firstFactors
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty m] [Nonempty n]
    {A : Matrix m n ℝ} (trace : RealHouseholderBidiagonalizationStepTrace A) :
    {p : Matrix m m ℝ × Matrix n n ℝ //
      p.1 = (realBidiagonalizationStepOracle (m := m) (n := n)).U A ∧
      p.2 = (realBidiagonalizationStepOracle (m := m) (n := n)).V A ∧
      IsHouseholderProduct p.1 ∧
      IsHouseholderProduct p.2 ∧
      IsOrthogonalMatrix p.1 ∧
      IsOrthogonalMatrix p.2 ∧
      BidiagonalizationReady m n (p.1ᵀ * A * p.2)} := by
  refine ⟨((realBidiagonalizationStepOracle (m := m) (n := n)).U A,
    (realBidiagonalizationStepOracle (m := m) (n := n)).V A), ?_⟩
  rcases trace.firstStep with ⟨U, V, hU, hV, hcert⟩
  subst U
  subst V
  exact ⟨rfl, rfl, hcert⟩

/-- The decomposition in a real first-step trace admits ordered Householder products
for both final orthogonal factors. -/
theorem RealHouseholderBidiagonalizationStepTrace.toHouseholderProduct
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    {A : Matrix m n ℝ} :
    RealHouseholderBidiagonalizationStepTrace A →
      HasLeftRightHouseholderProductBidiagonalization A :=
  hasLeftRightHouseholderProduct_of_hasOrthogonalBidiagonalization ∘
    RealHouseholderBidiagonalizationStepTrace.decomposition

/-- Every real matrix on finite ordered axes admits an orthogonal bidiagonalization
with a trace of the actual first spectral step when both axes are nonempty. -/
theorem exists_householder_bidiagonalization_with_boundary_step_trace
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℝ) :
    RealHouseholderBidiagonalizationStepTrace A where
  decomposition := exists_orthogonal_bidiagonalization A
  firstStep := fun [hm : Nonempty m] [hn : Nonempty n] => by
    let U : Matrix m m ℝ := (realBidiagonalizationStepOracle (m := m) (n := n)).U A
    let V : Matrix n n ℝ := (realBidiagonalizationStepOracle (m := m) (n := n)).V A
    have hUunit : IsUnitaryMatrix U :=
      (realBidiagonalizationStepOracle (m := m) (n := n)).unitary_U A
    have hVunit : IsUnitaryMatrix V :=
      (realBidiagonalizationStepOracle (m := m) (n := n)).unitary_V A
    have hUorth : IsOrthogonalMatrix U := by
      simpa [U, IsUnitaryMatrix, IsOrthogonalMatrix] using hUunit.1
    have hVorth : IsOrthogonalMatrix V := by
      simpa [V, IsUnitaryMatrix, IsOrthogonalMatrix] using hVunit.1
    have hready : BidiagonalizationReady m n (Uᵀ * A * V) := by
      simpa [U, V] using
        (realBidiagonalizationStepOracle (m := m) (n := n)).ready A
    exact
      ⟨U, V, rfl, rfl,
        isHouseholderProduct_of_isOrthogonalMatrix U hUorth,
        isHouseholderProduct_of_isOrthogonalMatrix V hVorth,
        hUorth, hVorth, hready⟩

/-- Every real matrix on finite ordered axes has an upper bidiagonal factorization
whose final left and right orthogonal factors are ordered Householder products. -/
theorem exists_leftRight_householder_product_bidiagonalization
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℝ) :
    HasLeftRightHouseholderProductBidiagonalization A :=
  (exists_householder_bidiagonalization_with_boundary_step_trace A).toHouseholderProduct

end RealSpectral

end MatDecompFormal.Instances
