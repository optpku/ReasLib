/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Matrix.OrthonormalBasis
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Strategy

/-!
# SVD Spectral Step

This file starts the concrete spectral construction behind the SVD
`SVDBlockReadyOracle`. The right singular data is extracted from the Hermitian
positive semidefinite matrix `Aᴴ * A`.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework
open scoped ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype n] in
/-- The right Gram matrix used in the standard SVD construction. -/
noncomputable def svdRightGram (A : Matrix m n ℂ) : Matrix n n ℂ :=
  Aᴴ * A

omit [Fintype n] in
/-- The right Gram matrix `Aᴴ * A` is Hermitian. -/
lemma svdRightGram_isHermitian (A : Matrix m n ℂ) :
    (svdRightGram A).IsHermitian := by
  simpa [svdRightGram] using Matrix.isHermitian_conjTranspose_mul_self A

/-- The right Gram matrix `Aᴴ * A` is positive semidefinite. -/
lemma svdRightGram_posSemidef (A : Matrix m n ℂ) :
    (svdRightGram A).PosSemidef := by
  simpa [svdRightGram] using Matrix.posSemidef_conjTranspose_mul_self A

/-- Eigenvalues of `Aᴴ * A`, indexed by the column type. -/
noncomputable def svdRightEigenvalue [DecidableEq n] (A : Matrix m n ℂ) (j : n) : ℝ :=
  (svdRightGram_isHermitian A).eigenvalues j

/-- Each column-indexed eigenvalue of the right Gram matrix is nonnegative. -/
lemma svdRightEigenvalue_nonneg [DecidableEq n] (A : Matrix m n ℂ) (j : n) :
    0 ≤ svdRightEigenvalue A j := by
  simpa [svdRightEigenvalue] using (svdRightGram_posSemidef A).eigenvalues_nonneg j

/-- Singular values from the right Gram matrix. -/
noncomputable def svdSingularValue [DecidableEq n] (A : Matrix m n ℂ) (j : n) : ℝ :=
  Real.sqrt (svdRightEigenvalue A j)

/-- Each singular value of `A` is nonnegative. -/
lemma svdSingularValue_nonneg [DecidableEq n] (A : Matrix m n ℂ) (j : n) :
    0 ≤ svdSingularValue A j := by
  exact Real.sqrt_nonneg _

/-- The right eigenbasis of `Aᴴ * A`. -/
noncomputable def svdRightBasis [DecidableEq n] (A : Matrix m n ℂ) :
    OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
  (svdRightGram_isHermitian A).eigenvectorBasis

/-- The right unitary matrix whose columns are the right singular vectors. -/
noncomputable def svdRightUnitary [DecidableEq n] (A : Matrix m n ℂ) :
    Matrix n n ℂ :=
  (svdRightGram_isHermitian A).eigenvectorUnitary

/-- The matrix of right singular vectors is unitary. -/
lemma svdRightUnitary_unitary [DecidableEq n] (A : Matrix m n ℂ) :
    IsUnitaryMatrix (svdRightUnitary A) := by
  constructor
  · simpa [svdRightUnitary] using
      (show ((svdRightGram_isHermitian A).eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          ((svdRightGram_isHermitian A).eigenvectorUnitary : Matrix n n ℂ) = 1 by
        exact Unitary.coe_star_mul_self _)
  · simpa [svdRightUnitary] using
      (show ((svdRightGram_isHermitian A).eigenvectorUnitary : Matrix n n ℂ) *
          ((svdRightGram_isHermitian A).eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 by
        exact Unitary.coe_mul_star_self _)

/-- The right Gram matrix acts on the `j`th right basis vector by its corresponding eigenvalue. -/
lemma svdRightGram_mulVec_rightBasis [DecidableEq n] (A : Matrix m n ℂ) (j : n) :
    (svdRightGram A) *ᵥ ⇑(svdRightBasis A j) =
      (svdRightEigenvalue A j : ℂ) • ⇑(svdRightBasis A j) := by
  simpa [svdRightBasis, svdRightEigenvalue] using
    (svdRightGram_isHermitian A).mulVec_eigenvectorBasis j

/-- The conjugate dot product of the images of `v` and `w` under `A` equals the conjugate dot
product of `v` with the image of `w` under `Aᴴ * A`. -/
lemma image_star_dotProduct_image_eq_gram
    (A : Matrix m n ℂ) (v w : n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) =
      star v ⬝ᵥ ((svdRightGram A) *ᵥ w) := by
  calc
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ w)
        = (star (A *ᵥ v) ᵥ* A) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec]
    _ = ((star v ᵥ* Aᴴ) ᵥ* A) ⬝ᵥ w := by
      have h : star (A *ᵥ v) = star v ᵥ* Aᴴ := by
        simpa using (Matrix.vecMul_conjTranspose A (star v)).symm
      rw [h]
    _ = (star v ᵥ* (Aᴴ * A)) ⬝ᵥ w := by
      rw [Matrix.vecMul_vecMul]
    _ = star v ⬝ᵥ ((svdRightGram A) *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec]
      simp [svdRightGram]

/-- The conjugate dot product of the images of right basis vectors `i` and `j` equals their original
conjugate dot product scaled by the Gram eigenvalue at `j`. -/
lemma svdRightBasis_image_star_dotProduct_image [DecidableEq n]
    (A : Matrix m n ℂ) (i j : n) :
    star (A *ᵥ ⇑(svdRightBasis A i)) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A j)) =
      (svdRightEigenvalue A j : ℂ) *
        (star ⇑(svdRightBasis A i) ⬝ᵥ ⇑(svdRightBasis A j)) := by
  rw [image_star_dotProduct_image_eq_gram]
  rw [svdRightGram_mulVec_rightBasis]
  simp [dotProduct_smul]

/-- The conjugate dot product of right basis vectors is the Kronecker delta. -/
lemma svdRightBasis_star_dotProduct [DecidableEq n]
    (A : Matrix m n ℂ) (i j : n) :
    star ⇑(svdRightBasis A i) ⬝ᵥ ⇑(svdRightBasis A j) =
      if i = j then 1 else 0 := by
  exact star_dotProduct_orthonormalBasis_apply (svdRightBasis A) i j

/-- Images of right basis vectors at distinct indices are orthogonal. -/
lemma svdRightBasis_image_star_dotProduct_image_of_ne [DecidableEq n]
    (A : Matrix m n ℂ) {i j : n} (hij : i ≠ j) :
    star (A *ᵥ ⇑(svdRightBasis A i)) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A j)) = 0 := by
  rw [svdRightBasis_image_star_dotProduct_image]
  simp [svdRightBasis_star_dotProduct, hij]

/-- The squared length of the image of the `j`th right basis vector is its Gram eigenvalue, viewed
in `ℂ`. -/
lemma svdRightBasis_image_star_dotProduct_image_self [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) :
    star (A *ᵥ ⇑(svdRightBasis A j)) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A j)) =
      (svdRightEigenvalue A j : ℂ) := by
  rw [svdRightBasis_image_star_dotProduct_image]
  simp [svdRightBasis_star_dotProduct]

/-- The square of the `j`th singular value is its Gram eigenvalue. -/
lemma svdSingularValue_sq [DecidableEq n] (A : Matrix m n ℂ) (j : n) :
    (svdSingularValue A j) ^ 2 = svdRightEigenvalue A j := by
  exact Real.sq_sqrt (svdRightEigenvalue_nonneg A j)

/-- In complex arithmetic, the `j`th singular value times itself is its Gram eigenvalue. -/
lemma svdSingularValue_mul_self_complex [DecidableEq n] (A : Matrix m n ℂ) (j : n) :
    (svdSingularValue A j : ℂ) * (svdSingularValue A j : ℂ) =
      (svdRightEigenvalue A j : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq]
  exact congrArg (fun x : ℝ => (x : ℂ)) (svdSingularValue_sq A j)

/-- The image of a right basis vector with positive Gram eigenvalue is nonzero. -/
lemma svdRightBasis_image_ne_zero_of_pos_eigenvalue [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) (hpos : 0 < svdRightEigenvalue A j) :
    A *ᵥ ⇑(svdRightBasis A j) ≠ 0 := by
  intro hzero
  have hdot :
      star (A *ᵥ ⇑(svdRightBasis A j)) ⬝ᵥ
          (A *ᵥ ⇑(svdRightBasis A j)) = 0 := by
    simp [hzero]
  have hzero_eigen : (svdRightEigenvalue A j : ℂ) = 0 := by
    rw [← svdRightBasis_image_star_dotProduct_image_self A j]
    exact hdot
  exact hpos.ne' (Complex.ofReal_inj.mp hzero_eigen)

/-- The image of the `j`th right basis vector scaled by the inverse singular value. This gives the
zero vector when the singular value is zero. -/
noncomputable def svdLeftHeadVectorOfPositive [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) : EuclideanSpace ℂ m :=
  WithLp.toLp 2 (((svdSingularValue A j : ℂ)⁻¹) •
    (A *ᵥ ⇑(svdRightBasis A j)))

/-- The coordinates of the left vector are the right basis image scaled by the inverse singular
value. -/
lemma svdLeftHeadVectorOfPositive_apply [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) :
    ⇑(svdLeftHeadVectorOfPositive A j) =
      ((svdSingularValue A j : ℂ)⁻¹) •
        (A *ᵥ ⇑(svdRightBasis A j)) := by
  rfl

/-- For a positive Gram eigenvalue, the inverse-scaled right basis image has unit length. -/
lemma svdLeftHeadVectorOfPositive_star_dotProduct_self [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) (hpos : 0 < svdRightEigenvalue A j) :
    star ⇑(svdLeftHeadVectorOfPositive A j) ⬝ᵥ
        ⇑(svdLeftHeadVectorOfPositive A j) = 1 := by
  let σ : ℝ := svdSingularValue A j
  let σc : ℂ := (σ : ℂ)
  let x : m → ℂ := A *ᵥ ⇑(svdRightBasis A j)
  have hσpos : 0 < σ := by
    dsimp [σ, svdSingularValue]
    exact Real.sqrt_pos.2 hpos
  have hσc_ne : σc ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr hσpos.ne'
  have hx : star x ⬝ᵥ x = σc * σc := by
    dsimp [x, σc, σ]
    rw [svdRightBasis_image_star_dotProduct_image_self]
    exact (svdSingularValue_mul_self_complex A j).symm
  have hstar : star (σc⁻¹ • x) = σc⁻¹ • star x := by
    ext i
    simp [σc]
  calc
    star ⇑(svdLeftHeadVectorOfPositive A j) ⬝ᵥ
        ⇑(svdLeftHeadVectorOfPositive A j)
        = star (σc⁻¹ • x) ⬝ᵥ (σc⁻¹ • x) := by
      rfl
    _ = σc⁻¹ * (σc⁻¹ * (star x ⬝ᵥ x)) := by
      rw [hstar]
      simp [smul_eq_mul]
    _ = 1 := by
      rw [hx]
      field_simp [hσc_ne]

/-- For a positive Gram eigenvalue, the right basis image is the singular value times the
corresponding left vector. -/
lemma svdRightBasis_image_eq_singularValue_smul_leftHead [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) (hpos : 0 < svdRightEigenvalue A j) :
    A *ᵥ ⇑(svdRightBasis A j) =
      (svdSingularValue A j : ℂ) • ⇑(svdLeftHeadVectorOfPositive A j) := by
  let σ : ℝ := svdSingularValue A j
  let σc : ℂ := (σ : ℂ)
  let x : m → ℂ := A *ᵥ ⇑(svdRightBasis A j)
  have hσpos : 0 < σ := by
    dsimp [σ, svdSingularValue]
    exact Real.sqrt_pos.2 hpos
  have hσc_ne : σc ≠ 0 := Complex.ofReal_ne_zero.mpr hσpos.ne'
  calc
    A *ᵥ ⇑(svdRightBasis A j) = x := rfl
    _ = σc • (σc⁻¹ • x) := by
      ext i
      simp [σc, hσc_ne, smul_eq_mul]
    _ = (svdSingularValue A j : ℂ) • ⇑(svdLeftHeadVectorOfPositive A j) := by
      rfl

/-- The inverse-scaled image of right basis vector `i` is orthogonal to the image of right basis
vector `j` when `i ≠ j`. -/
lemma svdLeftHeadVectorOfPositive_head_row_zero [DecidableEq n]
    (A : Matrix m n ℂ) (i j : n) (hij : i ≠ j) :
    star ⇑(svdLeftHeadVectorOfPositive A i) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A j)) = 0 := by
  let σ : ℝ := svdSingularValue A i
  let σc : ℂ := (σ : ℂ)
  let xi : m → ℂ := A *ᵥ ⇑(svdRightBasis A i)
  have hstar : star ⇑(svdLeftHeadVectorOfPositive A i) = σc⁻¹ • star xi := by
    ext k
    simp [svdLeftHeadVectorOfPositive, xi, σc, σ]
  calc
    star ⇑(svdLeftHeadVectorOfPositive A i) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A j))
        = σc⁻¹ * (star xi ⬝ᵥ (A *ᵥ ⇑(svdRightBasis A j))) := by
      rw [hstar]
      simp [smul_eq_mul]
    _ = 0 := by
      rw [svdRightBasis_image_star_dotProduct_image_of_ne A hij]
      simp

/-- For a positive Gram eigenvalue, the coefficient of the right basis image along its corresponding
left vector is the singular value. -/
lemma svdLeftHeadVectorOfPositive_head_entry [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) (hpos : 0 < svdRightEigenvalue A j) :
    star ⇑(svdLeftHeadVectorOfPositive A j) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A j)) =
      (svdSingularValue A j : ℂ) := by
  rw [svdRightBasis_image_eq_singularValue_smul_leftHead A j hpos]
  rw [dotProduct_smul]
  rw [svdLeftHeadVectorOfPositive_star_dotProduct_self A j hpos]
  simp

/-- If the right head has positive Gram eigenvalue and the left basis contains the matched left
vector at its head, the right head image has zero coefficient at every other left basis index. -/
lemma svdLeftBasis_head_col_zero_of_head_eq_positive
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (leftHead : m) (rightHead : n)
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (hhead : b leftHead = svdLeftHeadVectorOfPositive A rightHead)
    (hpos : 0 < svdRightEigenvalue A rightHead)
    (i : m) (hi : i ≠ leftHead) :
    star ⇑(b i) ⬝ᵥ (A *ᵥ ⇑(svdRightBasis A rightHead)) = 0 := by
  calc
    star ⇑(b i) ⬝ᵥ (A *ᵥ ⇑(svdRightBasis A rightHead))
        = star ⇑(b i) ⬝ᵥ
            ((svdSingularValue A rightHead : ℂ) •
              ⇑(svdLeftHeadVectorOfPositive A rightHead)) := by
      rw [svdRightBasis_image_eq_singularValue_smul_leftHead A rightHead hpos]
    _ = (svdSingularValue A rightHead : ℂ) *
          (star ⇑(b i) ⬝ᵥ ⇑(svdLeftHeadVectorOfPositive A rightHead)) := by
      simp
    _ = (svdSingularValue A rightHead : ℂ) *
          (star ⇑(b i) ⬝ᵥ ⇑(b leftHead)) := by
      rw [← hhead]
    _ = 0 := by
      rw [star_dotProduct_orthonormalBasis_apply]
      simp [hi]

/-- For a positive Gram eigenvalue at the right head, its matched left vector is an orthonormal
family on the singleton left head. -/
lemma svdLeftHeadVectorOfPositive_singleton_orthonormal
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (leftHead : m) (rightHead : n)
    (hpos : 0 < svdRightEigenvalue A rightHead) :
    Orthonormal ℂ
      (({leftHead} : Set m).domRestrict
        (fun _ : m => svdLeftHeadVectorOfPositive A rightHead)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
  rw [ite_eq_left hij]
  change
    inner ℂ (svdLeftHeadVectorOfPositive A rightHead)
      (svdLeftHeadVectorOfPositive A rightHead) = 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm]
  exact svdLeftHeadVectorOfPositive_star_dotProduct_self A rightHead hpos

/-- An orthonormal basis whose vector at the designated left head is the normalized right basis
image for the given positive Gram eigenvalue. -/
noncomputable def svdLeftBasisOfPositive
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (leftHead : m) (rightHead : n)
    (hpos : 0 < svdRightEigenvalue A rightHead) :
    OrthonormalBasis m ℂ (EuclideanSpace ℂ m) :=
  Classical.choose
    (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℂ) (E := EuclideanSpace ℂ m) (ι := m)
      (by simp)
      (v := fun _ : m => svdLeftHeadVectorOfPositive A rightHead)
      (s := {leftHead})
      (svdLeftHeadVectorOfPositive_singleton_orthonormal A leftHead rightHead hpos))

/-- The chosen left basis has the normalized image of the right head vector at its designated left
head for a positive Gram eigenvalue. -/
lemma svdLeftBasisOfPositive_head
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (leftHead : m) (rightHead : n)
    (hpos : 0 < svdRightEigenvalue A rightHead) :
    svdLeftBasisOfPositive A leftHead rightHead hpos leftHead =
      svdLeftHeadVectorOfPositive A rightHead := by
  have hspec :=
    Classical.choose_spec
      (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (𝕜 := ℂ) (E := EuclideanSpace ℂ m) (ι := m)
        (by simp)
        (v := fun _ : m => svdLeftHeadVectorOfPositive A rightHead)
        (s := {leftHead})
        (svdLeftHeadVectorOfPositive_singleton_orthonormal A leftHead rightHead hpos))
  exact hspec leftHead (by simp)

/-- For a positive Gram eigenvalue at the right head, its right basis image has zero coefficient
away from the head of the chosen left basis. -/
lemma svdLeftBasisOfPositive_head_col_zero
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (leftHead : m) (rightHead : n)
    (hpos : 0 < svdRightEigenvalue A rightHead)
    (i : m) (hi : i ≠ leftHead) :
    star ⇑(svdLeftBasisOfPositive A leftHead rightHead hpos i) ⬝ᵥ
        (A *ᵥ ⇑(svdRightBasis A rightHead)) = 0 := by
  exact
    svdLeftBasis_head_col_zero_of_head_eq_positive A leftHead rightHead
      (svdLeftBasisOfPositive A leftHead rightHead hpos)
      (svdLeftBasisOfPositive_head A leftHead rightHead hpos) hpos i hi

/-- Left and right orthonormal bases and a nonnegative coefficient for a fixed matrix. The matrix
sends the right head vector to the coefficient times the left head vector. In these bases the head
entry is the coefficient and all other head row and head column entries vanish. -/
structure SVDHeadBasisWitness
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) where
  leftBasis : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)
  rightBasis : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)
  sigma : ℝ
  sigma_nonneg : 0 ≤ sigma
  head_image :
    A *ᵥ ⇑(rightBasis (headElem (α := n))) =
      (sigma : ℂ) • ⇑(leftBasis (headElem (α := m)))
  head_entry :
    star ⇑(leftBasis (headElem (α := m))) ⬝ᵥ
      (A *ᵥ ⇑(rightBasis (headElem (α := n)))) = (sigma : ℂ)
  head_row_zero :
    ∀ j : n, j ≠ headElem (α := n) →
      star ⇑(leftBasis (headElem (α := m))) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis j)) = 0
  head_col_zero :
    ∀ i : m, i ≠ headElem (α := m) →
      star ⇑(leftBasis i) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis (headElem (α := n)))) = 0

/-- Head basis data using the original right basis when the Gram eigenvalue at the head is positive.
-/
noncomputable def svdHeadBasisWitnessOfPositiveHead
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ)
    (hpos : 0 < svdRightEigenvalue A (headElem (α := n))) :
    SVDHeadBasisWitness m n A where
  leftBasis :=
    svdLeftBasisOfPositive A (headElem (α := m)) (headElem (α := n)) hpos
  rightBasis := svdRightBasis A
  sigma := svdSingularValue A (headElem (α := n))
  sigma_nonneg := svdSingularValue_nonneg A (headElem (α := n))
  head_image := by
    rw [svdRightBasis_image_eq_singularValue_smul_leftHead A (headElem (α := n)) hpos]
    rw [← svdLeftBasisOfPositive_head A (headElem (α := m)) (headElem (α := n)) hpos]
  head_entry := by
    have hhead_fun :
        ⇑(svdLeftBasisOfPositive A (headElem (α := m)) (headElem (α := n)) hpos
            (headElem (α := m))) =
          ⇑(svdLeftHeadVectorOfPositive A (headElem (α := n))) :=
      congrArg (fun v : EuclideanSpace ℂ m => ⇑v)
        (svdLeftBasisOfPositive_head A (headElem (α := m)) (headElem (α := n)) hpos)
    rw [hhead_fun]
    exact svdLeftHeadVectorOfPositive_head_entry A (headElem (α := n)) hpos
  head_row_zero := by
    intro j hj
    have hhead_fun :
        ⇑(svdLeftBasisOfPositive A (headElem (α := m)) (headElem (α := n)) hpos
            (headElem (α := m))) =
          ⇑(svdLeftHeadVectorOfPositive A (headElem (α := n))) :=
      congrArg (fun v : EuclideanSpace ℂ m => ⇑v)
        (svdLeftBasisOfPositive_head A (headElem (α := m)) (headElem (α := n)) hpos)
    rw [hhead_fun]
    exact svdLeftHeadVectorOfPositive_head_row_zero A (headElem (α := n)) j (Ne.symm hj)
  head_col_zero := by
    intro i hi
    exact svdLeftBasisOfPositive_head_col_zero A
      (headElem (α := m)) (headElem (α := n)) hpos i hi

/-- Swapping `a` and `b` sends an index distinct from `a` to one distinct from `b`. -/
lemma swap_apply_ne_right_of_ne_left
    {α : Type*} [DecidableEq α] (a b j : α) (hj : j ≠ a) :
    Equiv.swap a b j ≠ b := by
  intro h
  have h' : j = Equiv.swap a b b := by
    simpa only [Equiv.swap_apply_eq_iff] using h
  exact hj (by simpa using h')

/-- The inverse of a swap acts on each index by the same swap. -/
lemma swap_symm_apply
    {α : Type*} [DecidableEq α] (a b j : α) :
    (Equiv.swap a b).symm j = Equiv.swap a b j := by
  simp [Equiv.symm_swap]

/-- Head basis data obtained by swapping a right basis vector with positive Gram eigenvalue into the
head position. -/
noncomputable def svdHeadBasisWitnessOfPositiveIndex
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) (k : n) (hpos : 0 < svdRightEigenvalue A k) :
    SVDHeadBasisWitness m n A where
  leftBasis :=
    svdLeftBasisOfPositive A (headElem (α := m)) k hpos
  rightBasis :=
    (svdRightBasis A).reindex (Equiv.swap (headElem (α := n)) k)
  sigma := svdSingularValue A k
  sigma_nonneg := svdSingularValue_nonneg A k
  head_image := by
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply, Equiv.swap_apply_left]
    rw [svdRightBasis_image_eq_singularValue_smul_leftHead A k hpos]
    rw [← svdLeftBasisOfPositive_head A (headElem (α := m)) k hpos]
  head_entry := by
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply, Equiv.swap_apply_left]
    have hhead_fun :
        ⇑(svdLeftBasisOfPositive A (headElem (α := m)) k hpos
            (headElem (α := m))) =
          ⇑(svdLeftHeadVectorOfPositive A k) :=
      congrArg (fun v : EuclideanSpace ℂ m => ⇑v)
        (svdLeftBasisOfPositive_head A (headElem (α := m)) k hpos)
    rw [hhead_fun]
    exact svdLeftHeadVectorOfPositive_head_entry A k hpos
  head_row_zero := by
    intro j hj
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply]
    have hhead_fun :
        ⇑(svdLeftBasisOfPositive A (headElem (α := m)) k hpos
            (headElem (α := m))) =
          ⇑(svdLeftHeadVectorOfPositive A k) :=
      congrArg (fun v : EuclideanSpace ℂ m => ⇑v)
        (svdLeftBasisOfPositive_head A (headElem (α := m)) k hpos)
    rw [hhead_fun]
    exact svdLeftHeadVectorOfPositive_head_row_zero A k
      (Equiv.swap (headElem (α := n)) k j)
      (Ne.symm (swap_apply_ne_right_of_ne_left (headElem (α := n)) k j hj))
  head_col_zero := by
    intro i hi
    rw [OrthonormalBasis.reindex_apply]
    rw [swap_symm_apply, Equiv.swap_apply_left]
    exact svdLeftBasisOfPositive_head_col_zero A
      (headElem (α := m)) k hpos i hi

/-- A matrix is zero if all eigenvalues of its right Gram matrix vanish. -/
lemma matrix_eq_zero_of_svdRightEigenvalue_eq_zero
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ)
    (hzero : ∀ j : n, svdRightEigenvalue A j = 0) :
    A = 0 := by
  have hgram_zero : svdRightGram A = 0 := by
    have heigs : (svdRightGram_isHermitian A).eigenvalues = 0 := by
      ext j
      exact hzero j
    simpa using (svdRightGram_isHermitian A).eigenvalues_eq_zero_iff.mp heigs
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa [svdRightGram] using hgram_zero)

/-- The zero matrix has head basis data given by the coordinate bases and coefficient zero. -/
noncomputable def svdHeadBasisWitnessOfZeroMatrix
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) (hA : A = 0) :
    SVDHeadBasisWitness m n A where
  leftBasis := EuclideanSpace.basisFun m ℂ
  rightBasis := EuclideanSpace.basisFun n ℂ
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

/-- When the right Gram spectrum vanishes, the matrix has head basis data given by the coordinate
bases and coefficient zero. -/
noncomputable def svdHeadBasisWitnessOfZeroEigenvalues
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ)
    (hzero : ∀ j : n, svdRightEigenvalue A j = 0) :
    SVDHeadBasisWitness m n A :=
  svdHeadBasisWitnessOfZeroMatrix A
    (matrix_eq_zero_of_svdRightEigenvalue_eq_zero A hzero)

/-- Head basis data for a matrix, obtained from a positive Gram eigenvalue if one exists and from
the zero matrix case otherwise. -/
noncomputable def svdHeadBasisWitness
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) :
    SVDHeadBasisWitness m n A := by
  classical
  by_cases hpos_exists : ∃ k : n, 0 < svdRightEigenvalue A k
  · let k := Classical.choose hpos_exists
    exact svdHeadBasisWitnessOfPositiveIndex A k (Classical.choose_spec hpos_exists)
  · have hzero : ∀ j : n, svdRightEigenvalue A j = 0 := by
      intro j
      have hnonneg : 0 ≤ svdRightEigenvalue A j := svdRightEigenvalue_nonneg A j
      have hnotpos : ¬ 0 < svdRightEigenvalue A j := by
        intro hj
        exact hpos_exists ⟨j, hj⟩
      exact le_antisymm (not_lt.mp hnotpos) hnonneg
    exact svdHeadBasisWitnessOfZeroEigenvalues A hzero

/-- For each matrix, left and right orthonormal bases and a nonnegative coefficient. The matrix
sends the right head vector to the coefficient times the left head vector. In these bases the head
entry is the coefficient and all other head row and head column entries vanish. -/
structure SVDHeadBasisData
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] where
  leftBasis : (A : Matrix m n ℂ) → OrthonormalBasis m ℂ (EuclideanSpace ℂ m)
  rightBasis : (A : Matrix m n ℂ) → OrthonormalBasis n ℂ (EuclideanSpace ℂ n)
  sigma : Matrix m n ℂ → ℝ
  sigma_nonneg : ∀ A, 0 ≤ sigma A
  head_image :
    ∀ A,
      A *ᵥ ⇑(rightBasis A (headElem (α := n))) =
        (sigma A : ℂ) • ⇑(leftBasis A (headElem (α := m)))
  head_entry :
    ∀ A,
      star ⇑(leftBasis A (headElem (α := m))) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis A (headElem (α := n)))) = (sigma A : ℂ)
  head_row_zero :
    ∀ A (j : n), j ≠ headElem (α := n) →
      star ⇑(leftBasis A (headElem (α := m))) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis A j)) = 0
  head_col_zero :
    ∀ A (i : m), i ≠ headElem (α := m) →
      star ⇑(leftBasis A i) ⬝ᵥ
        (A *ᵥ ⇑(rightBasis A (headElem (α := n)))) = 0

/-- A witness for each matrix gives a family of head bases and coefficients satisfying the head
equations. -/
noncomputable def svdHeadBasisDataOfWitnessFamily
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (witness : (A : Matrix m n ℂ) → SVDHeadBasisWitness m n A) :
    SVDHeadBasisData m n where
  leftBasis := fun A => (witness A).leftBasis
  rightBasis := fun A => (witness A).rightBasis
  sigma := fun A => (witness A).sigma
  sigma_nonneg := fun A => (witness A).sigma_nonneg
  head_image := fun A => (witness A).head_image
  head_entry := fun A => (witness A).head_entry
  head_row_zero := fun A => (witness A).head_row_zero
  head_col_zero := fun A => (witness A).head_col_zero

/-- A family of head bases and coefficients given by the right Gram spectral construction for each
matrix. -/
noncomputable def svdHeadBasisData
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    SVDHeadBasisData m n :=
  svdHeadBasisDataOfWitnessFamily (fun A => svdHeadBasisWitness A)

/-- The unitary matrix with columns given by the chosen left basis of `A`. -/
noncomputable def SVDHeadBasisData.leftUnitary
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (data : SVDHeadBasisData m n) (A : Matrix m n ℂ) : Matrix m m ℂ :=
  matrixOfOrthonormalBasis (data.leftBasis A)

/-- The unitary matrix with columns given by the chosen right basis of `A`. -/
noncomputable def SVDHeadBasisData.rightUnitary
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (data : SVDHeadBasisData m n) (A : Matrix m n ℂ) : Matrix n n ℂ :=
  matrixOfOrthonormalBasis (data.rightBasis A)

/-- Entry `(i, j)` of the transformed matrix is the conjugate dot product of the `i`th left basis
vector with the image of the `j`th right basis vector. -/
lemma svdHeadBasisData_entry
    {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (data : SVDHeadBasisData m n) (A : Matrix m n ℂ) (i : m) (j : n) :
    ((data.leftUnitary A)ᴴ * A * (data.rightUnitary A)) i j =
      star ⇑(data.leftBasis A i) ⬝ᵥ (A *ᵥ ⇑(data.rightBasis A j)) := by
  exact matrixOfOrthonormalBasis_mul_entry A (data.leftBasis A) (data.rightBasis A) i j

/-- For each matrix `A`, unitary factors `U A` and `V A` and a nonnegative real coefficient `sigma
A`. In the head-tail indexing of `(U A)ᴴ * A * (V A)`, the head block is the coefficient cast to `ℂ`
and the two adjacent blocks vanish. -/
structure SVDHeadSingularVectorData
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] where
  U : Matrix m n ℂ → Matrix m m ℂ
  V : Matrix m n ℂ → Matrix n n ℂ
  sigma : Matrix m n ℂ → ℝ
  sigma_nonneg : ∀ A, 0 ≤ sigma A
  unitary_U : ∀ A, IsUnitaryMatrix (U A)
  unitary_V : ∀ A, IsUnitaryMatrix (V A)
  head_block :
    ∀ A,
      let B := Matrix.reindex (headTailEquiv (α := m)) (headTailEquiv (α := n))
        ((U A)ᴴ * A * (V A))
      B.toBlocks₁₁ = (fun _ _ : Unit => (sigma A : ℂ)) ∧
        B.toBlocks₁₂ = 0 ∧ B.toBlocks₂₁ = 0

/-- The unitary factors give block readiness for each matrix, witnessed by the specified nonnegative
head coefficient. -/
noncomputable def svdBlockReadyOracleOfHeadSingularVectorData
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (data : SVDHeadSingularVectorData m n) :
    SVDBlockReadyOracle m n where
  U := data.U
  V := data.V
  unitary_U := data.unitary_U
  unitary_V := data.unitary_V
  blockReady := by
    intro A
    rcases data.head_block A with ⟨h11, h12, h21⟩
    exact ⟨data.sigma A, data.sigma_nonneg A, h11, h12, h21⟩

/-- The column matrices of the chosen bases are unitary factors with the specified scalar head block
and zero adjacent blocks. -/
noncomputable def svdHeadSingularVectorDataOfHeadBasisData
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (data : SVDHeadBasisData m n) :
    SVDHeadSingularVectorData m n where
  U := data.leftUnitary
  V := data.rightUnitary
  sigma := data.sigma
  sigma_nonneg := data.sigma_nonneg
  unitary_U := fun A => matrixOfOrthonormalBasis_unitary (data.leftBasis A)
  unitary_V := fun A => matrixOfOrthonormalBasis_unitary (data.rightBasis A)
  head_block := by
    intro A
    let B := Matrix.reindex (headTailEquiv (α := m)) (headTailEquiv (α := n))
      ((data.leftUnitary A)ᴴ * A * (data.rightUnitary A))
    constructor
    · ext i j
      change
        ((data.leftUnitary A)ᴴ * A * (data.rightUnitary A))
            (headElem (α := m)) (headElem (α := n)) = (data.sigma A : ℂ)
      rw [svdHeadBasisData_entry data A]
      exact data.head_entry A
    · constructor
      · ext i j
        change
          ((data.leftUnitary A)ᴴ * A * (data.rightUnitary A))
              (headElem (α := m)) (j : n) = 0
        rw [svdHeadBasisData_entry data A]
        exact data.head_row_zero A _ j.2
      · ext i j
        change
          ((data.leftUnitary A)ᴴ * A * (data.rightUnitary A))
              (i : m) (headElem (α := n)) = 0
        rw [svdHeadBasisData_entry data A]
        exact data.head_col_zero A _ i.2

end MatDecompFormal.Instances
