/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import ReasLib.LinearAlgebra.Matrix.Unitary
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Recursive
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Driver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular

/-!
# Givens QR factorization

A sweep of embedded two-coordinate rotations zeros the first column below the least index.
The shared head-tail recursion gives ordinary QR and QR with an orthogonal factor expressed
as an ordered product of Givens rotations. The complex sweep uses conjugated coefficients
and provides ordered factors for both the sweep multiplier and its adjoint.
-/

namespace MatDecompFormal.Instances

universe u v

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Components.Properties
open MatDecompFormal.Framework

/-- The Euclidean norm of the real coordinate pair `(a, b)`. -/
noncomputable def givensRadius (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2)

/--
The cosine coefficient for the pair `(a, b)`, given by `a` divided by the radius, with value
one at zero radius.
-/
noncomputable def givensC (a b : ℝ) : ℝ :=
  if _h : givensRadius a b = 0 then 1 else a / givensRadius a b

/--
The sine coefficient for the pair `(a, b)`, given by `b` divided by the radius, with value
zero at zero radius.
-/
noncomputable def givensS (a b : ℝ) : ℝ :=
  if _h : givensRadius a b = 0 then 0 else b / givensRadius a b

/-- The square of the radius is the sum of the squares of the two coordinates. -/
lemma givensRadius_sq (a b : ℝ) : givensRadius a b ^ 2 = a ^ 2 + b ^ 2 := by
  unfold givensRadius
  simpa using (Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity))

/-- If the radius of a real pair vanishes, both coordinates vanish. -/
lemma givensRadius_eq_zero_imp (a b : ℝ) (h : givensRadius a b = 0) : a = 0 ∧ b = 0 := by
  have hs : a ^ 2 + b ^ 2 = 0 := by
    have hsq : givensRadius a b ^ 2 = 0 := by simpa [h]
    rw [givensRadius_sq] at hsq
    exact hsq
  have ha : a = 0 := by nlinarith
  have hb : b = 0 := by nlinarith
  exact ⟨ha, hb⟩

/-- The real Givens coefficients have sum of squares one, including at the zero pair. -/
lemma givensC_sq_add_givensS_sq (a b : ℝ) :
    givensC a b ^ 2 + givensS a b ^ 2 = 1 := by
  by_cases h : givensRadius a b = 0
  · simp [givensC, givensS, h]
  · have hr2 : givensRadius a b ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 h
    have hc : givensC a b = a / givensRadius a b := by simp [givensC, h]
    have hs : givensS a b = b / givensRadius a b := by simp [givensS, h]
    rw [hc, hs]
    calc
      (a / givensRadius a b) ^ 2 + (b / givensRadius a b) ^ 2
          = (a ^ 2 + b ^ 2) / (givensRadius a b ^ 2) := by
              field_simp [h]
      _ = (givensRadius a b ^ 2) / (givensRadius a b ^ 2) := by rw [← givensRadius_sq]
      _ = 1 := by exact div_self hr2

/-- The real Givens rotation sends the second coordinate of `(a, b)` to zero. -/
lemma givens_annihilate_second (a b : ℝ) :
    -(givensS a b) * a + (givensC a b) * b = 0 := by
  by_cases h : givensRadius a b = 0
  · rcases givensRadius_eq_zero_imp a b h with ⟨ha, hb⟩
    simp [givensC, givensS, ha, hb]
  · have hc : givensC a b = a / givensRadius a b := by simp [givensC, h]
    have hs : givensS a b = b / givensRadius a b := by simp [givensS, h]
    rw [hc, hs]
    field_simp [h]
    ring

/-- The first coordinate after rotating `(a, b)` is its Euclidean norm. -/
lemma givens_head_value (a b : ℝ) :
    (givensC a b) * a + (givensS a b) * b = givensRadius a b := by
  by_cases h : givensRadius a b = 0
  · rcases givensRadius_eq_zero_imp a b h with ⟨ha, hb⟩
    simp [givensC, givensS, h, givensRadius, ha, hb]
  · have hc : givensC a b = a / givensRadius a b := by simp [givensC, h]
    have hs : givensS a b = b / givensRadius a b := by simp [givensS, h]
    rw [hc, hs]
    calc
      (a / givensRadius a b) * a + (b / givensRadius a b) * b
          = (a ^ 2 + b ^ 2) / givensRadius a b := by
              field_simp [h]
      _ = givensRadius a b ^ 2 / givensRadius a b := by rw [← givensRadius_sq]
      _ = givensRadius a b := by
            field_simp [h]

section PairSplit

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]

/-- The tail indices other than the selected index `i`. -/
abbrev GivensRestIdx (i : QRTailIdx ι) := {x : QRTailIdx ι // x ≠ i}

/-- The equivalence between the singleton tail index `i` and `Unit`. -/
noncomputable def singledTailEquivUnit (i : QRTailIdx ι) :
    {x : QRTailIdx ι // x = i} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨i, rfl⟩
  left_inv := by intro x; rcases x with ⟨x, rfl⟩; rfl
  right_inv := by intro u; cases u; rfl

/-- Split the tail into the selected index `i` and its complement. -/
noncomputable def givensTailSplitEquiv (i : QRTailIdx ι) :
    QRTailIdx ι ≃ Unit ⊕ GivensRestIdx i :=
  (Equiv.sumCompl fun x : QRTailIdx ι => x = i).symm.trans
    (Equiv.sumCongr (singledTailEquivUnit i) (Equiv.refl _))

/--
Split the index type into the ordered pair of the least index and `i`, followed by the
remaining tail.
-/
noncomputable def givensPairEquiv (i : QRTailIdx ι) :
    ι ≃ (Unit ⊕ Unit) ⊕ GivensRestIdx i :=
  (headTailEquiv (α := ι)).trans <|
    (Equiv.sumCongr (Equiv.refl _) (givensTailSplitEquiv i)).trans <|
      (Equiv.sumAssoc Unit Unit (GivensRestIdx i)).symm

/-- The pair equivalence sends the least index to the first coordinate of the rotation block. -/
@[simp] theorem givensPairEquiv_apply_head (i : QRTailIdx ι) :
    givensPairEquiv i (headElem (α := ι)) = Sum.inl (Sum.inl ()) := by
  simp [givensPairEquiv]

/-- The pair equivalence sends `i` to the second coordinate of the rotation block. -/
@[simp] theorem givensPairEquiv_apply_target (i : QRTailIdx ι) :
    givensPairEquiv i i.1 = Sum.inl (Sum.inr ()) := by
  simp [givensPairEquiv, givensTailSplitEquiv]

/-- The first rotation coordinate corresponds to the least index. -/
@[simp] theorem givensPairEquiv_symm_apply_head (i : QRTailIdx ι) :
    (givensPairEquiv i).symm (Sum.inl (Sum.inl ())) = headElem (α := ι) := by
  apply (givensPairEquiv i).injective
  simp

/-- The second rotation coordinate corresponds to the selected tail index `i`. -/
@[simp] theorem givensPairEquiv_symm_apply_target (i : QRTailIdx ι) :
    (givensPairEquiv i).symm (Sum.inl (Sum.inr ())) = i.1 := by
  apply (givensPairEquiv i).injective
  simp

end PairSplit

section MatrixStep

section GenericCSDefinitions

variable {R : Type v} [Semiring R] [Neg R]

/-- The two-coordinate Givens block with rows `(c, s)` and `(-s, c)`. -/
noncomputable def givens2x2CS (c s : R) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R :=
  fromBlocks
    (Matrix.of fun _ _ : Unit ↦ c)
    (Matrix.of fun _ _ : Unit ↦ s)
    (Matrix.of fun _ _ : Unit ↦ -s)
    (Matrix.of fun _ _ : Unit ↦ c)

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The direct sum of the Givens block and the identity on the complement `γ`. -/
noncomputable def givensEmbeddedBlockMatrix
    (γ : Type u) [Fintype γ] [DecidableEq γ] (c s : R) :
    Matrix ((Unit ⊕ Unit) ⊕ γ) ((Unit ⊕ Unit) ⊕ γ) R :=
  fromBlocks (givens2x2CS c s) 0 0 1

/-- The Givens block and its identity complement, transported to the original coordinates by `e`. -/
noncomputable def givensEmbeddedMatrix
    {γ : Type u} [Fintype γ] [DecidableEq γ]
    (e : ι ≃ (Unit ⊕ Unit) ⊕ γ) (c s : R) : Matrix ι ι R :=
  Matrix.reindex e.symm e.symm (givensEmbeddedBlockMatrix γ c s)

/--
A normalized Givens block with `c ^ 2 + s ^ 2 = 1`, embedded on two coordinates and acting
as the identity on the complement.
-/
def IsGivensMatrix (Q : Matrix ι ι R) : Prop :=
  ∃ (γ : Type u) (_ : Fintype γ) (_ : DecidableEq γ)
      (e : ι ≃ (Unit ⊕ Unit) ⊕ γ) (c s : R),
    c ^ 2 + s ^ 2 = 1 ∧ Q = givensEmbeddedMatrix e c s

/-- A matrix that is the ordered product of a list of embedded Givens matrices. -/
def IsGivensProduct (Q : Matrix ι ι R) : Prop :=
  IsProductOf IsGivensMatrix Q

end GenericCSDefinitions

section GenericCSTranspose

variable {R : Type v} [Semiring R] [InvolutiveNeg R]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [Semiring R] in
/-- Transposing the two-coordinate Givens block negates its sine coefficient. -/
lemma givens2x2CS_transpose (c s : R) :
    (givens2x2CS c s)ᵀ = givens2x2CS c (-s) := by
  ext i j <;> cases i <;> cases j <;> simp [givens2x2CS]

/-- Transposing the Givens block with an identity complement negates the sine coefficient. -/
lemma givensEmbeddedBlockMatrix_transpose
    {γ : Type u} [Fintype γ] [DecidableEq γ] (c s : R) :
    (givensEmbeddedBlockMatrix γ c s)ᵀ = givensEmbeddedBlockMatrix γ c (-s) := by
  simp [givensEmbeddedBlockMatrix, givens2x2CS_transpose, Matrix.fromBlocks_transpose]

/-- Transposition keeps the embedding `e` and negates the sine coefficient. -/
lemma givensEmbeddedMatrix_transpose
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {γ : Type u} [Fintype γ] [DecidableEq γ]
    (e : ι ≃ (Unit ⊕ Unit) ⊕ γ) (c s : R) :
    (givensEmbeddedMatrix e c s)ᵀ = givensEmbeddedMatrix e c (-s) := by
  simp [givensEmbeddedMatrix, givensEmbeddedBlockMatrix_transpose, Matrix.transpose_reindex]

end GenericCSTranspose

section GenericCS

variable {R : Type v} [Semiring R] [InvolutiveNeg R]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/--
An embedded Givens matrix remains Givens under transpose when squaring is invariant under
negation.
-/
lemma isGivensMatrix_transpose_of_neg_sq
    (hneg_sq : ∀ s : R, (-s) ^ 2 = s ^ 2)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι R}
    (hQ : IsGivensMatrix Q) :
    IsGivensMatrix Qᵀ := by
  rcases hQ with ⟨γ, _, _, e, c, s, hcs, rfl⟩
  refine ⟨γ, inferInstance, inferInstance, e, c, -s, ?_, ?_⟩
  · calc
      c ^ 2 + (-s) ^ 2 = c ^ 2 + s ^ 2 := by rw [hneg_sq s]
      _ = 1 := hcs
  · simpa using givensEmbeddedMatrix_transpose (e := e) c s

/-- Over a ring, the transpose of an embedded Givens matrix is an embedded Givens matrix. -/
lemma isGivensMatrix_transpose
    {R : Type v} [Ring R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι R}
    (hQ : IsGivensMatrix Q) :
    IsGivensMatrix Qᵀ := by
  exact isGivensMatrix_transpose_of_neg_sq (fun s => by noncomm_ring) hQ

end GenericCS

section GenericCSOrthogonal

variable {R : Type v} [Semiring R] [Neg R]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/--
The Givens block is transpose-left orthogonal if the two diagonal entries of its transpose
times itself are one and the two off-diagonal entries are zero.
-/
lemma isOrthogonalMatrix_givens2x2CS_of_entries (c s : R)
    (hdiag₁ : c * c + (-s) * (-s) = 1)
    (hoff₁ : c * s + (-s) * c = 0)
    (hoff₂ : s * c + c * (-s) = 0)
    (hdiag₂ : s * s + c * c = 1) :
    IsOrthogonalMatrix (givens2x2CS c s) := by
  rw [IsOrthogonalMatrix]
  ext i j <;> cases i <;> cases j <;>
    simp [givens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type,
      hdiag₁, hoff₁, hoff₂, hdiag₂]

/--
Over a ring, commuting coefficients with sum of squares one give a transpose-left orthogonal
Givens block.
-/
lemma isOrthogonalMatrix_givens2x2CS
    {R : Type v} [Ring R] (c s : R)
    (hcomm : c * s = s * c) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsOrthogonalMatrix (givens2x2CS c s) := by
  exact isOrthogonalMatrix_givens2x2CS_of_entries c s
    (by
      calc
        c * c + (-s) * (-s) = c ^ 2 + s ^ 2 := by noncomm_ring
        _ = 1 := hcs)
    (by
      rw [neg_mul, hcomm]
      abel)
    (by
      rw [mul_neg, ← hcomm]
      abel)
    (by
      rw [add_comm]
      simpa [pow_two] using hcs)

end GenericCSOrthogonal

section GenericCSCommSemiring

variable {R : Type v} [CommSemiring R] [InvolutiveNeg R]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/--
Over a commutative semiring with involutive negation that preserves squares, transposing a
Givens product reverses and transposes its factors, yielding a Givens product.
-/
lemma isGivensProduct_transpose_of_neg_sq
    (hneg_sq : ∀ s : R, (-s) ^ 2 = s ^ 2)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι R}
    (hQ : IsGivensProduct Q) :
    IsGivensProduct Qᵀ := by
  exact isProductOf_transpose
    IsGivensMatrix
    (h_mem := fun M hM => isGivensMatrix_transpose_of_neg_sq hneg_sq hM)
    hQ

/-- Over a commutative ring, the transpose of a Givens product is a Givens product. -/
lemma isGivensProduct_transpose
    {R : Type v} [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι R}
    (hQ : IsGivensProduct Q) :
    IsGivensProduct Qᵀ := by
  exact isGivensProduct_transpose_of_neg_sq (fun s => by ring) hQ

end GenericCSCommSemiring

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- A factorization `A = Q * R'` with `Q` an orthogonal Givens product and `R'` upper triangular. -/
abbrev HasGivensQR {R : Type v} [Semiring R] [Neg R] (A : Matrix ι ι R) : Prop :=
  HasStructuredQR IsGivensProduct A

/-- Existence of a QR factorization whose orthogonal factor is a Givens product. -/
abbrev HasGivensProductQR {R : Type v} [Semiring R] [Neg R] (A : Matrix ι ι R) : Prop :=
  HasGivensQR A

/--
A QR factorization together with an ordered list of embedded Givens matrices whose product
is the final orthogonal factor.
-/
abbrev GivensQRTrace {R : Type v} [Semiring R] [Neg R] (A : Matrix ι ι R) : Prop :=
  QRProductTrace IsGivensMatrix A

variable [Nonempty ι]

/-- The real Givens block obtained from the normalized coefficients of the pair `(a, b)`. -/
noncomputable def givens2x2 (a b : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  givens2x2CS (givensC a b) (givensS a b)

/-- The Givens block determined by any real pair is orthogonal. -/
lemma isOrthogonalMatrix_givens2x2 (a b : ℝ) :
    IsOrthogonalMatrix (givens2x2 a b) := by
  exact isOrthogonalMatrix_givens2x2CS (givensC a b) (givensS a b)
    (mul_comm (givensC a b) (givensS a b))
    (givensC_sq_add_givensS_sq a b)

/--
In split coordinates, use the head and target entries of the first column of `A` to choose a
real Givens block and extend it by the identity.
-/
noncomputable def givensPairBlockMatrix (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    Matrix ((Unit ⊕ Unit) ⊕ GivensRestIdx i) ((Unit ⊕ Unit) ⊕ GivensRestIdx i) ℝ :=
  fromBlocks
    (givens2x2 (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    0 0 1

/--
In split coordinates, apply the block with coefficients `c` and `s` to the head and target
pair and the identity to the remaining tail.
-/
noncomputable def givensPairBlockMatrixCS {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R) :
    Matrix ((Unit ⊕ Unit) ⊕ GivensRestIdx i) ((Unit ⊕ Unit) ⊕ GivensRestIdx i) R :=
  givensEmbeddedBlockMatrix (GivensRestIdx i) c s

/--
The real Givens matrix on the least index and `i`, chosen from their entries in the first
column of `A`.
-/
noncomputable def givensPairMatrix (i : QRTailIdx ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.reindex (givensPairEquiv i).symm (givensPairEquiv i).symm
    (givensPairBlockMatrix i A)

/--
The embedded block with coefficients `c` and `s` on the least index and the selected tail
index `i`.
-/
noncomputable def givensPairMatrixCS {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R) : Matrix ι ι R :=
  givensEmbeddedMatrix (givensPairEquiv i) c s

/--
If `c ^ 2 + s ^ 2 = 1`, the head and target block in the original coordinates is an embedded
Givens matrix.
-/
lemma givensPairMatrixCS_isGivensMatrix
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsGivensMatrix (givensPairMatrixCS i c s) := by
  refine ⟨GivensRestIdx i, inferInstance, inferInstance,
    (show ι ≃ (Unit ⊕ Unit) ⊕ GivensRestIdx i from givensPairEquiv i), c, s, hcs, ?_⟩
  rfl

/-- A normalized head and target block is a Givens product with one factor. -/
lemma givensPairMatrixCS_isGivensProduct
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsGivensProduct (givensPairMatrixCS i c s) := by
  refine ⟨[givensPairMatrixCS i c s], ?_, ?_⟩
  · intro M hM
    simp at hM
    rcases hM with rfl
    exact givensPairMatrixCS_isGivensMatrix i c s hcs
  · simp [matrixProduct]

/--
Extending an orthogonal two-coordinate block by the identity gives an orthogonal matrix in
split coordinates.
-/
lemma isOrthogonalMatrix_givensPairBlockMatrixCS_of_orthogonal
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R)
    (h2 : IsOrthogonalMatrix (givens2x2CS c s)) :
    IsOrthogonalMatrix (givensPairBlockMatrixCS i c s) := by
  rw [givensPairBlockMatrixCS, givensEmbeddedBlockMatrix, IsOrthogonalMatrix]
  change (givens2x2CS c s)ᵀ * givens2x2CS c s = 1 at h2
  calc
    (fromBlocks (givens2x2CS c s) 0 0 (1 : Matrix (GivensRestIdx i) (GivensRestIdx i) R))ᵀ *
        fromBlocks (givens2x2CS c s) 0 0 (1 : Matrix (GivensRestIdx i) (GivensRestIdx i) R)
      = fromBlocks ((givens2x2CS c s)ᵀ * givens2x2CS c s) 0 0
          (1 : Matrix (GivensRestIdx i) (GivensRestIdx i) R) := by
            simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    _ = fromBlocks (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R) 0 0
          (1 : Matrix (GivensRestIdx i) (GivensRestIdx i) R) := by rw [h2]
    _ = 1 := Matrix.fromBlocks_one

/--
Commuting ring coefficients with sum of squares one give an orthogonal identity extension in
split coordinates.
-/
lemma isOrthogonalMatrix_givensPairBlockMatrixCS
    {R : Type v} [Ring R]
    (i : QRTailIdx ι) (c s : R)
    (hcomm : c * s = s * c) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsOrthogonalMatrix (givensPairBlockMatrixCS i c s) := by
  exact isOrthogonalMatrix_givensPairBlockMatrixCS_of_orthogonal i c s
    (isOrthogonalMatrix_givens2x2CS c s hcomm hcs)

/--
Orthogonality of the identity-extended block in split coordinates implies orthogonality in
the original coordinates.
-/
lemma isOrthogonalMatrix_givensPairMatrixCS_of_block
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R)
    (hblock : IsOrthogonalMatrix (givensPairBlockMatrixCS i c s)) :
    IsOrthogonalMatrix (givensPairMatrixCS i c s) := by
  rw [givensPairMatrixCS]
  exact (isOrthogonalMatrix_reindex (e := givensPairEquiv i)
    (Q := Matrix.reindex (givensPairEquiv i).symm (givensPairEquiv i).symm
      (givensPairBlockMatrixCS i c s))).2 (by
        simpa [givensEmbeddedMatrix, givensPairMatrixCS, givensPairBlockMatrixCS] using hblock)

/--
An orthogonal two-coordinate block gives an orthogonal head and target matrix in the
original coordinates.
-/
lemma isOrthogonalMatrix_givensPairMatrixCS_of_orthogonal
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R)
    (h2 : IsOrthogonalMatrix (givens2x2CS c s)) :
    IsOrthogonalMatrix (givensPairMatrixCS i c s) := by
  exact isOrthogonalMatrix_givensPairMatrixCS_of_block i c s
    (isOrthogonalMatrix_givensPairBlockMatrixCS_of_orthogonal i c s h2)

/--
Commuting ring coefficients with sum of squares one give an orthogonal head and target
matrix in the original coordinates.
-/
lemma isOrthogonalMatrix_givensPairMatrixCS
    {R : Type v} [Ring R]
    (i : QRTailIdx ι) (c s : R)
    (hcomm : c * s = s * c) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsOrthogonalMatrix (givensPairMatrixCS i c s) := by
  exact isOrthogonalMatrix_givensPairMatrixCS_of_orthogonal i c s
    (isOrthogonalMatrix_givens2x2CS c s hcomm hcs)

/--
Under left multiplication, the target entry in the first column becomes `-s` times the head
entry plus `c` times the target entry.
-/
lemma givensPairMatrixCS_mul_apply_target_head
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R) (A : Matrix ι ι R) :
    ((givensPairMatrixCS i c s) * A) i.1 (headElem (α := ι)) =
      -s * A (headElem (α := ι)) (headElem (α := ι)) + c * A i.1 (headElem (α := ι)) := by
  let e := givensPairEquiv i
  let Ablk := Matrix.reindex e e A
  have hmul :
      (givensPairMatrixCS i c s) * A =
        Matrix.reindex e.symm e.symm (givensPairBlockMatrixCS i c s * Ablk) := by
    simpa [givensPairMatrixCS, givensEmbeddedMatrix, givensPairBlockMatrixCS, Ablk, e] using
      (Matrix.reindexLinearEquiv_mul R R e.symm e.symm e.symm
        (givensPairBlockMatrixCS i c s) Ablk)
  have hentry := congrArg (fun M => M i.1 (headElem (α := ι))) hmul
  simpa [Ablk, e, givensPairBlockMatrixCS, givensEmbeddedBlockMatrix, givens2x2CS,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply] using hentry

/--
Under left multiplication, the head entry in the first column becomes `c` times the head
entry plus `s` times the target entry.
-/
lemma givensPairMatrixCS_mul_apply_head_head
    {R : Type v} [Semiring R] [Neg R]
    (i : QRTailIdx ι) (c s : R) (A : Matrix ι ι R) :
    ((givensPairMatrixCS i c s) * A) (headElem (α := ι)) (headElem (α := ι)) =
      c * A (headElem (α := ι)) (headElem (α := ι)) + s * A i.1 (headElem (α := ι)) := by
  let e := givensPairEquiv i
  let Ablk := Matrix.reindex e e A
  have hmul :
      (givensPairMatrixCS i c s) * A =
        Matrix.reindex e.symm e.symm (givensPairBlockMatrixCS i c s * Ablk) := by
    simpa [givensPairMatrixCS, givensEmbeddedMatrix, givensPairBlockMatrixCS, Ablk, e] using
      (Matrix.reindexLinearEquiv_mul R R e.symm e.symm e.symm
        (givensPairBlockMatrixCS i c s) Ablk)
  have hentry := congrArg (fun M => M (headElem (α := ι)) (headElem (α := ι))) hmul
  simpa [Ablk, e, givensPairBlockMatrixCS, givensEmbeddedBlockMatrix, givens2x2CS,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply] using hentry

/-- Under left multiplication, the first-column entry at a tail index `k ≠ i` is unchanged. -/
lemma givensPairMatrixCS_mul_apply_other_head
    {R : Type v} [Semiring R] [Neg R]
    (i k : QRTailIdx ι) (c s : R) (A : Matrix ι ι R) (hk : k ≠ i) :
    ((givensPairMatrixCS i c s) * A) k.1 (headElem (α := ι)) = A k.1 (headElem (α := ι)) := by
  let e := givensPairEquiv i
  let Ablk := Matrix.reindex e e A
  let krest : GivensRestIdx i := ⟨k, hk⟩
  have hkrow : e k.1 = Sum.inr krest := by
    apply e.symm.injective
    simp [e, krest, givensPairEquiv, givensTailSplitEquiv]
  have hmul :
      (givensPairMatrixCS i c s) * A =
        Matrix.reindex e.symm e.symm (givensPairBlockMatrixCS i c s * Ablk) := by
    simpa [givensPairMatrixCS, givensEmbeddedMatrix, givensPairBlockMatrixCS, Ablk, e] using
      (Matrix.reindexLinearEquiv_mul R R e.symm e.symm e.symm
        (givensPairBlockMatrixCS i c s) Ablk)
  have hentry := congrArg (fun M => M k.1 (headElem (α := ι))) hmul
  simpa [Ablk, e, krest, hkrow, givensPairBlockMatrixCS, givensEmbeddedBlockMatrix,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.one_apply] using! hentry

/-- On a subsingleton index type, the identity and `A` give a Givens QR factorization of `A`. -/
lemma base_givensQR_subsingleton
    {R : Type v} [Semiring R] [Neg R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Subsingleton ι]
    (A : Matrix ι ι R) :
    HasGivensQR A := by
  refine ⟨1, A, ?_, ?_, ?_, ?_⟩
  · exact isProductOf_one IsGivensMatrix
  · exact isOrthogonalMatrix_one
  · exact isUpperTriangular_of_subsingleton A
  · simp

/--
Given a Givens QR factorization of `H * A`, multiply its orthogonal factor by `Hᵀ` on the
left to factor `A`. This uses orthogonality of `H` and `Hᵀ` and the Givens product condition
on `Hᵀ`.
-/
theorem givens_transport_of_orthogonal_left_of_transpose
    {R : Type v} [CommSemiring R] [Neg R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (H A : Matrix ι ι R)
    (hH_prod_T : IsGivensProduct Hᵀ)
    (hH_orth : IsOrthogonalMatrix H)
    (hH_orth_T : IsOrthogonalMatrix Hᵀ)
    (hQR : HasGivensQR (H * A)) :
    HasGivensQR A := by
  rcases hQR with ⟨Q, R', hQ_prod, hQ_orth, hR, hEq⟩
  refine ⟨Hᵀ * Q, R', ?_, ?_, hR, ?_⟩
  · exact isProductOf_mul IsGivensMatrix hH_prod_T hQ_prod
  · exact isOrthogonalMatrix_mul hH_orth_T hQ_orth
  · calc
      A = (Hᵀ * H) * A := by
        have hHH := congrArg (fun M => M * A) hH_orth
        simpa [IsOrthogonalMatrix, Matrix.mul_assoc] using hHH.symm
      _ = Hᵀ * (H * A) := by rw [Matrix.mul_assoc]
      _ = Hᵀ * (Q * R') := by rw [hEq]
      _ = (Hᵀ * Q) * R' := by rw [Matrix.mul_assoc]

/--
Over a commutative ring, a Givens QR factorization of `H * A` gives one of `A` when `H` is
an orthogonal Givens product.
-/
theorem givens_transport_of_orthogonal_left
    {R : Type v} [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (H A : Matrix ι ι R)
    (hH_prod : IsGivensProduct H)
    (hH_orth : IsOrthogonalMatrix H)
    (hQR : HasGivensQR (H * A)) :
    HasGivensQR A := by
  exact givens_transport_of_orthogonal_left_of_transpose H A
    (isGivensProduct_transpose hH_prod)
    hH_orth
    (isOrthogonalMatrix_transpose hH_orth)
    hQR

/--
The real head and target matrix is the embedded block obtained by inserting the normalized
coefficients of the two first-column entries.
-/
lemma givensPairMatrix_eq_givensPairMatrixCS (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    givensPairMatrix i A =
      givensPairMatrixCS i
        (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
        (givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι)))) := by
  simp [givensPairMatrix, givensPairMatrixCS, givensPairBlockMatrix, givensEmbeddedMatrix,
    givensEmbeddedBlockMatrix, givensPairBlockMatrixCS, givens2x2, givens2x2CS]

/-- The real head and target matrix is an embedded Givens matrix. -/
lemma givensPairMatrix_isGivensMatrix (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    IsGivensMatrix (givensPairMatrix i A) := by
  rw [givensPairMatrix_eq_givensPairMatrixCS i A]
  exact givensPairMatrixCS_isGivensMatrix i
    (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (givensC_sq_add_givensS_sq
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))))

/-- The real head and target matrix is a Givens product. -/
lemma givensPairMatrix_isGivensProduct (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    IsGivensProduct (givensPairMatrix i A) := by
  rw [givensPairMatrix_eq_givensPairMatrixCS i A]
  exact givensPairMatrixCS_isGivensProduct i
    (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (givensC_sq_add_givensS_sq
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))))

/-- The real head and target rotation in split coordinates is orthogonal. -/
lemma isOrthogonalMatrix_givensPairBlockMatrix (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    IsOrthogonalMatrix (givensPairBlockMatrix i A) := by
  simpa [givensPairBlockMatrix, givensPairBlockMatrixCS, givens2x2]
    using! isOrthogonalMatrix_givensPairBlockMatrixCS i
      (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
      (givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
      (mul_comm _ _)
      (givensC_sq_add_givensS_sq
        (A (headElem (α := ι)) (headElem (α := ι)))
        (A i.1 (headElem (α := ι))))

/-- The real head and target rotation in the original coordinates is orthogonal. -/
lemma isOrthogonalMatrix_givensPairMatrix (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    IsOrthogonalMatrix (givensPairMatrix i A) := by
  rw [givensPairMatrix_eq_givensPairMatrixCS i A]
  exact isOrthogonalMatrix_givensPairMatrixCS i
    (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (mul_comm _ _)
    (givensC_sq_add_givensS_sq
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))))

/--
Left multiplication by the real head and target rotation zeros the selected tail entry in
the first column.
-/
lemma givensPairMatrix_mul_apply_target_head (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    ((givensPairMatrix i A) * A) i.1 (headElem (α := ι)) = 0 := by
  rw [givensPairMatrix_eq_givensPairMatrixCS i A]
  rw [givensPairMatrixCS_mul_apply_target_head]
  simpa using
    (givens_annihilate_second
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))))

/--
Left multiplication by the real head and target rotation puts the radius of the two original
first-column entries at the head.
-/
lemma givensPairMatrix_mul_apply_head_head (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    ((givensPairMatrix i A) * A) (headElem (α := ι)) (headElem (α := ι)) =
      givensRadius (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))) := by
  rw [givensPairMatrix_eq_givensPairMatrixCS i A]
  rw [givensPairMatrixCS_mul_apply_head_head]
  simpa using
    (givens_head_value
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))))

end MatrixStep



section Sweep

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]

/--
The inverse pair equivalence sends each coordinate of the complement to its original tail
index in the matrix.
-/
@[simp] theorem givensPairEquiv_symm_apply_rest (i : QRTailIdx ι) (k : GivensRestIdx i) :
    (givensPairEquiv i).symm (Sum.inr k) = k.1.1 := by
  apply (givensPairEquiv i).injective
  simp [givensPairEquiv, givensTailSplitEquiv]

/--
The pair equivalence sends every remaining tail index to its coordinate in the complement
summand.
-/
@[simp] theorem givensPairEquiv_apply_rest (i : QRTailIdx ι) (k : GivensRestIdx i) :
    givensPairEquiv i k.1.1 = Sum.inr k := by
  apply (givensPairEquiv i).symm.injective
  simp [givensPairEquiv_symm_apply_rest]

/-- The real rotation at `i` leaves first-column entries at tail indices `k ≠ i` unchanged. -/
lemma givensPairMatrix_mul_apply_other_head
    (i k : QRTailIdx ι) (A : Matrix ι ι ℝ) (hk : k ≠ i) :
    ((givensPairMatrix i A) * A) k.1 (headElem (α := ι)) = A k.1 (headElem (α := ι)) := by
  rw [givensPairMatrix_eq_givensPairMatrixCS i A]
  exact givensPairMatrixCS_mul_apply_other_head i k
    (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    (givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))
    A hk

/-- A list enumerating every tail index once for a full first-column sweep. -/
noncomputable def qrGivensTailList (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Nonempty ι] : List (QRTailIdx ι) :=
  (Finset.univ : Finset (QRTailIdx ι)).toList

/--
Sweep the supplied tail list by left multiplication, choosing the coefficients for each
target from the current matrix.
-/
noncomputable def qrGivensSweepMatrixCS
    {R : Type v} [Semiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R) :
    List (QRTailIdx ι) → Matrix ι ι R → Matrix ι ι R
  | [], A => A
  | i :: is, A =>
      let cs := coeff i A
      qrGivensSweepMatrixCS coeff is (givensPairMatrixCS i cs.1 cs.2 * A)

/--
A sweep leaves the first-column entry of any omitted tail index unchanged for every
coefficient policy.
-/
lemma qrGivensSweepMatrixCS_preserves_head_of_not_mem
    {R : Type v} [Semiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R) :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι R) {k : QRTailIdx ι},
      k ∉ l →
        qrGivensSweepMatrixCS coeff l A k.1 (headElem (α := ι)) =
          A k.1 (headElem (α := ι))
  | [], A, k, _ => by simp [qrGivensSweepMatrixCS]
  | i :: is, A, k, hk => by
      have hk_ne : k ≠ i := by
        intro h
        exact hk (by simp [h])
      have hk_tail : k ∉ is := by
        intro hmem
        exact hk (by simp [hmem])
      let cs := coeff i A
      calc
        qrGivensSweepMatrixCS coeff (i :: is) A k.1 (headElem (α := ι))
            = qrGivensSweepMatrixCS coeff is ((givensPairMatrixCS i cs.1 cs.2) * A) k.1
                (headElem (α := ι)) := by simp [qrGivensSweepMatrixCS, cs]
        _ = ((givensPairMatrixCS i cs.1 cs.2) * A) k.1 (headElem (α := ι)) :=
              qrGivensSweepMatrixCS_preserves_head_of_not_mem coeff is
                ((givensPairMatrixCS i cs.1 cs.2) * A) hk_tail
        _ = A k.1 (headElem (α := ι)) :=
              givensPairMatrixCS_mul_apply_other_head i k cs.1 cs.2 A hk_ne

/--
If each coefficient choice zeros its target first-column entry, a duplicate-free sweep zeros
every listed entry.
-/
lemma qrGivensSweepMatrixCS_zero_of_mem
    {R : Type v} [Semiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R)
    (hzero : ∀ (i : QRTailIdx ι) (A : Matrix ι ι R),
      let cs := coeff i A
      ((givensPairMatrixCS i cs.1 cs.2) * A) i.1 (headElem (α := ι)) = 0) :
    ∀ {l : List (QRTailIdx ι)} (_hnd : l.Nodup) (A : Matrix ι ι R) {k : QRTailIdx ι},
      k ∈ l → qrGivensSweepMatrixCS coeff l A k.1 (headElem (α := ι)) = 0
  | [], _hnd, A, k, hk => by cases hk
  | i :: is, hnd, A, k, hk => by
      rcases List.nodup_cons.mp hnd with ⟨hi_not_mem, hnd_tail⟩
      rcases List.mem_cons.mp hk with hk_head | hk_tail
      · subst hk_head
        let cs := coeff k A
        calc
          qrGivensSweepMatrixCS coeff (k :: is) A k.1 (headElem (α := ι))
              = qrGivensSweepMatrixCS coeff is ((givensPairMatrixCS k cs.1 cs.2) * A) k.1
                  (headElem (α := ι)) := by simp [qrGivensSweepMatrixCS, cs]
          _ = ((givensPairMatrixCS k cs.1 cs.2) * A) k.1 (headElem (α := ι)) :=
                qrGivensSweepMatrixCS_preserves_head_of_not_mem coeff is
                  ((givensPairMatrixCS k cs.1 cs.2) * A) hi_not_mem
          _ = 0 := by simpa [cs] using hzero k A
      · let cs := coeff i A
        calc
          qrGivensSweepMatrixCS coeff (i :: is) A k.1 (headElem (α := ι))
              = qrGivensSweepMatrixCS coeff is ((givensPairMatrixCS i cs.1 cs.2) * A) k.1
                  (headElem (α := ι)) := by simp [qrGivensSweepMatrixCS, cs]
          _ = 0 := qrGivensSweepMatrixCS_zero_of_mem coeff hzero hnd_tail
            ((givensPairMatrixCS i cs.1 cs.2) * A) hk_tail

/--
Choose the normalized real coefficients from the current head and target entries in the
first column.
-/
noncomputable def qrGivensCoeff (i : QRTailIdx ι) (A : Matrix ι ι ℝ) : ℝ × ℝ :=
  (givensC (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))),
    givensS (A (headElem (α := ι)) (headElem (α := ι))) (A i.1 (headElem (α := ι))))

/-- The real coefficient policy zeros the target entry in one first-column step. -/
lemma qrGivensCoeff_zero (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    let cs := qrGivensCoeff i A
    ((givensPairMatrixCS i cs.1 cs.2) * A) i.1 (headElem (α := ι)) = 0 := by
  simpa only [qrGivensCoeff, ← givensPairMatrix_eq_givensPairMatrixCS] using
    givensPairMatrix_mul_apply_target_head i A

/--
The matrix obtained by sweeping a list of tail indices with the normalized real coefficient
policy.
-/
noncomputable def qrGivensSweepMatrix :
    List (QRTailIdx ι) → Matrix ι ι ℝ → Matrix ι ι ℝ :=
  qrGivensSweepMatrixCS qrGivensCoeff

/--
The accumulated left multiplier for the sweep. It starts at the identity for the empty list
and multiplies the first step on the right of the multiplier for the updated matrix.
-/
noncomputable def qrGivensSweepQCS
    {R : Type v} [Semiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R) :
    List (QRTailIdx ι) → Matrix ι ι R → Matrix ι ι R
  | [], _ => 1
  | i :: is, A =>
      let cs := coeff i A
      let G := givensPairMatrixCS i cs.1 cs.2
      let A' := G * A
      qrGivensSweepQCS coeff is A' * G

/--
Left multiplication by the accumulated sweep multiplier gives the matrix obtained by the
recursive sweep.
-/
lemma qrGivensSweepQCS_mul_eq
    {R : Type v} [Semiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R) :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι R),
      qrGivensSweepQCS coeff l A * A = qrGivensSweepMatrixCS coeff l A
  | [], A => by simp [qrGivensSweepQCS, qrGivensSweepMatrixCS]
  | i :: is, A => by
      simp [qrGivensSweepQCS, qrGivensSweepMatrixCS, qrGivensSweepQCS_mul_eq,
        Matrix.mul_assoc]

/--
If every coefficient pair has sum of squares one, the accumulated sweep multiplier is a
Givens product.
-/
lemma qrGivensSweepQCS_isGivensProduct
    {R : Type v} [Semiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R)
    (hcs : ∀ (i : QRTailIdx ι) (A : Matrix ι ι R),
      let cs := coeff i A
      cs.1 ^ 2 + cs.2 ^ 2 = 1) :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι R),
      IsGivensProduct (qrGivensSweepQCS coeff l A)
  | [], A => isProductOf_one IsGivensMatrix
  | i :: is, A => by
      let cs := coeff i A
      let G := givensPairMatrixCS i cs.1 cs.2
      let A' := G * A
      exact isProductOf_mul IsGivensMatrix
        (qrGivensSweepQCS_isGivensProduct coeff hcs is A')
        (givensPairMatrixCS_isGivensProduct i cs.1 cs.2 (by simpa [cs] using hcs i A))

omit [DecidableEq ι] in
/--
The real coefficient policy gives a pair with sum of squares one for every target and
current matrix.
-/
lemma qrGivensCoeff_norm (i : QRTailIdx ι) (A : Matrix ι ι ℝ) :
    let cs := qrGivensCoeff i A
    cs.1 ^ 2 + cs.2 ^ 2 = 1 := by
  simpa [qrGivensCoeff] using
    givensC_sq_add_givensS_sq
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι)))

/--
If every two-coordinate block from the coefficient policy is orthogonal, the accumulated
sweep multiplier is orthogonal.
-/
lemma qrGivensSweepQCS_isOrthogonalMatrix_of_steps
    {R : Type v} [CommSemiring R] [Neg R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R)
    (horth : ∀ (i : QRTailIdx ι) (A : Matrix ι ι R),
      let cs := coeff i A
      IsOrthogonalMatrix (givens2x2CS cs.1 cs.2)) :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι R),
      IsOrthogonalMatrix (qrGivensSweepQCS coeff l A)
  | [], A => by
      simpa [qrGivensSweepQCS] using (isOrthogonalMatrix_one)
  | i :: is, A => by
      simp only [qrGivensSweepQCS]
      let cs := coeff i A
      let G := givensPairMatrixCS i cs.1 cs.2
      let A' := G * A
      exact isOrthogonalMatrix_mul
        (qrGivensSweepQCS_isOrthogonalMatrix_of_steps coeff horth is A')
        (isOrthogonalMatrix_givensPairMatrixCS_of_orthogonal i cs.1 cs.2
          (by simpa [cs] using horth i A))

/--
Over a commutative ring, a coefficient policy with sum of squares one at every step gives an
orthogonal sweep multiplier.
-/
lemma qrGivensSweepQCS_isOrthogonalMatrix
    {R : Type v} [CommRing R]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R)
    (hcs : ∀ (i : QRTailIdx ι) (A : Matrix ι ι R),
      let cs := coeff i A
      cs.1 ^ 2 + cs.2 ^ 2 = 1) :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι R),
      IsOrthogonalMatrix (qrGivensSweepQCS coeff l A) := by
  exact qrGivensSweepQCS_isOrthogonalMatrix_of_steps coeff
    (fun i A => by
      let cs := coeff i A
      exact isOrthogonalMatrix_givens2x2CS cs.1 cs.2 (mul_comm _ _)
        (by simpa [cs] using hcs i A))

/-- The accumulated left multiplier for the sweep using the normalized real coefficient policy. -/
noncomputable def qrGivensSweepQ :
    List (QRTailIdx ι) → Matrix ι ι ℝ → Matrix ι ι ℝ :=
  qrGivensSweepQCS qrGivensCoeff

/-- Left multiplication by the accumulated real multiplier gives the real sweep's updated matrix. -/
lemma qrGivensSweepQ_mul_eq :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℝ),
      qrGivensSweepQ l A * A = qrGivensSweepMatrix l A := by
  intro l A
  simpa [qrGivensSweepQ, qrGivensSweepMatrix] using
    qrGivensSweepQCS_mul_eq qrGivensCoeff l A

/-- The real sweep multiplier is orthogonal for any list of tail indices. -/
lemma isOrthogonalMatrix_qrGivensSweepQ :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℝ),
      IsOrthogonalMatrix (qrGivensSweepQ l A) := by
  intro l A
  simpa [qrGivensSweepQ] using
    qrGivensSweepQCS_isOrthogonalMatrix qrGivensCoeff qrGivensCoeff_norm l A

/-- The real sweep preserves the first-column entry at each omitted tail index. -/
lemma qrGivensSweepMatrix_preserves_head_of_not_mem :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℝ) {k : QRTailIdx ι},
      k ∉ l →
        qrGivensSweepMatrix l A k.1 (headElem (α := ι)) = A k.1 (headElem (α := ι)) := by
  intro l A k hk
  simpa [qrGivensSweepMatrix] using
    (qrGivensSweepMatrixCS_preserves_head_of_not_mem qrGivensCoeff l A hk)

/-- The real sweep zeros the first-column entry at each index of a duplicate-free tail list. -/
lemma qrGivensSweepMatrix_zero_of_mem :
    ∀ {l : List (QRTailIdx ι)} (_hnd : l.Nodup) (A : Matrix ι ι ℝ) {k : QRTailIdx ι},
      k ∈ l → qrGivensSweepMatrix l A k.1 (headElem (α := ι)) = 0 := by
  intro l hnd A k hk
  simpa [qrGivensSweepMatrix] using
    (qrGivensSweepMatrixCS_zero_of_mem qrGivensCoeff qrGivensCoeff_zero hnd A hk)

/-- Sweeping all tail indices over the reals zeros the first column below the head. -/
lemma qrGivensSweepMatrix_ready (A : Matrix ι ι ℝ) :
    QRReady ι (qrGivensSweepMatrix (qrGivensTailList ι) A) := by
  ext i j
  cases j
  have hi_mem : i ∈ qrGivensTailList ι := by
    simpa [qrGivensTailList] using (show i ∈ (Finset.univ : Finset (QRTailIdx ι)) by simp)
  exact qrGivensSweepMatrix_zero_of_mem
    ((Finset.univ : Finset (QRTailIdx ι)).nodup_toList) A hi_mem

/-- The accumulated real sweep multiplier is a Givens product for any list of targets. -/
lemma qrGivensSweepQ_isGivensProduct :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℝ),
      IsGivensProduct (qrGivensSweepQ l A) := by
  intro l A
  simpa [qrGivensSweepQ] using
    qrGivensSweepQCS_isGivensProduct qrGivensCoeff qrGivensCoeff_norm l A

/--
Left multiplication by the full real sweep multiplier makes the first column zero below the
head.
-/
lemma qrGivensSweep_ready (A : Matrix ι ι ℝ) :
    QRReady ι (qrGivensSweepQ (qrGivensTailList ι) A * A) := by
  rw [qrGivensSweepQ_mul_eq]
  exact qrGivensSweepMatrix_ready A

/--
The first-column preparation by the full sweep from `coeff`, given orthogonality of its
multiplier and transpose and the law that it zeros the first column below the head.
-/
noncomputable def qrGivensTransformCS
    {R : Type v} [CommSemiring R] [Neg R]
    (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R)
    (horth : ∀ A : Matrix ι ι R,
      IsOrthogonalMatrix (qrGivensSweepQCS coeff (qrGivensTailList ι) A))
    (horthT : ∀ A : Matrix ι ι R,
      IsOrthogonalMatrix (qrGivensSweepQCS coeff (qrGivensTailList ι) A)ᵀ)
    (hready : ∀ A : Matrix ι ι R,
      QRReady ι (qrGivensSweepQCS coeff (qrGivensTailList ι) A * A)) :
    MatDecompFormal.Abstractions.Transformation (Matrix ι ι R) where
  T := { Q : Matrix ι ι R // IsOrthogonalMatrix Q ∧ IsOrthogonalMatrix Qᵀ }
  Goal := QRReady ι
  decGoal := by infer_instance
  apply := fun Q A => Q.1 * A
  find := fun A _ => ⟨qrGivensSweepQCS coeff (qrGivensTailList ι) A, horth A, horthT A⟩
  find_spec := by
    intro A _hA
    exact hready A

/--
The real first-column preparation by left multiplication with the orthogonal Givens sweep
multiplier.
-/
noncomputable def qrGivensTransform
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    MatDecompFormal.Abstractions.Transformation (Matrix ι ι ℝ) :=
  qrGivensTransformCS ι qrGivensCoeff
    (fun A => isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A)
    (fun A => by
      exact isOrthogonalMatrix_transpose
        (isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A))
    (fun A => by simpa [qrGivensSweepQ] using qrGivensSweep_ready A)

/--
Pair the first-column sweep from `coeff` with reduction to the trailing principal submatrix,
given orthogonality of the full multiplier and its transpose and the first-column zeroing
law.
-/
noncomputable def qrGivensStrategyCoreCS
    {R : Type v} [CommSemiring R] [Neg R]
    (coeff :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        QRTailIdx ι → Matrix ι ι R → R × R)
    (horth :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A))
    (horthT :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A)ᵀ)
    (hready :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          QRReady ι (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A * A)) :
    SquareStrategyCore R where
  SliceIdx := fun {ι} fι dι oι nι => @QRTailIdx ι fι oι nι
  sliceFintype := by
    intro ι fι dι oι nι
    infer_instance
  sliceDecEq := by
    intro ι fι dι oι nι
    infer_instance
  sliceLinearOrder := by
    intro ι fι dι oι nι
    infer_instance
  strategy := by
    intro ι fι dι oι nι
    refine
      { transform := qrGivensTransformCS ι (coeff ι) (horth ι) (horthT ι) (hready ι)
        reduction := qrHeadTailSubmatrixReduction ι
        goal_is_sliceable := by
          funext A
          rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (QRTailIdx ι)
        μ_mono := ?_
        slice_progress := ?_ }
    · intro A t
      simp
    · intro A hA
      have hlt : Fintype.card (QRTailIdx ι) < Fintype.card ι := by
        simpa [QRTailIdx] using
          (Fintype.card_subtype_lt
            (p := fun a : ι => a ≠ headElem (α := ι))
            (x := headElem (α := ι))
            (by simp))
      simpa using hlt
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

/--
The real QR strategy that prepares the first column by Givens rotations and reduces to the
trailing principal submatrix, measuring size by index cardinality.
-/
noncomputable def qrGivensStrategyCore : SquareStrategyCore ℝ :=
  qrGivensStrategyCoreCS
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] =>
      qrGivensCoeff)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A =>
      isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      exact isOrthogonalMatrix_transpose
        (isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A))
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using qrGivensSweep_ready A)

/--
Ordinary QR transport and tail lifting for a coefficient policy whose full sweep zeros the
first column below the head and whose multiplier and transpose are orthogonal.
-/
noncomputable def qr_givens_strategy_proofCS
    {R : Type v} [CommSemiring R] [Neg R]
    (coeff :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        QRTailIdx ι → Matrix ι ι R → R × R)
    (horth :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A))
    (horthT :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A)ᵀ)
    (hready :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          QRReady ι (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A * A)) :
    SquareStrategyProofData R QR_P (qrGivensStrategyCoreCS coeff horth horthT hready) where
  transport := by
    intro ι fι dι oι nι A B hBA hP
    rcases hBA with rfl | ⟨t, rfl⟩
    · exact hP
    · exact qr_transport_of_orthogonal_left_of_transpose t.1 A t.2.1 t.2.2 hP
  lift := by
    intro ι fι dι oι nι A hA hP
    exact qrReady_headTailSubmatrixLift A hA hP

/--
Ordinary QR transport back through the real Givens sweep and lifting from the trailing
principal submatrix of a QR-ready matrix.
-/
noncomputable def qr_givens_strategy_proof :=
  qr_givens_strategy_proofCS
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] =>
      qrGivensCoeff)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A =>
      isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      exact isOrthogonalMatrix_transpose
        (isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A))
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using qrGivensSweep_ready A)

/--
The real Givens sweep and trailing submatrix reduction together with their ordinary QR
transport and lifting laws.
-/
noncomputable def qr_givens_strategy_data : SquareStrategyData ℝ QR_P :=
  mkSquareStrategyData qrGivensStrategyCore qr_givens_strategy_proof

/--
The ordinary QR induction driver combining the zero-dimensional case with real Givens
preparation and trailing submatrix reduction.
-/
noncomputable def qr_givens_framework_inst : SquareSubtypeInductionInstance ℝ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    QR_P
    qr_base_univ
    qr_givens_strategy_data

/--
Every real square matrix on a finite linearly ordered index type with decidable equality
admits a QR factorization by Givens sweeps.
-/
theorem exists_qr_decomposition_givens_basic
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : HasQR A :=
  SquareSubtypeInductionInstance.prove_for_matrix (inst := qr_givens_framework_inst) A



section StrongVariant

/-- A Givens QR factorization gives an ordinary QR factorization by retaining its two factors. -/
lemma hasQR_of_hasGivensQR
    {R : Type v} [Semiring R] [Neg R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : HasGivensQR A) :
    HasQR A := by
  exact hasQR_of_hasStructuredQR hA

/--
A Givens QR factorization supplies an ordered list of rotations whose product is the final
orthogonal factor.
-/
lemma givensQRTrace_of_hasGivensQR
    {R : Type v} [Semiring R] [Neg R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : HasGivensQR A) :
    GivensQRTrace A := by
  exact qrProductTrace_of_hasStructuredQR hA

/-- A final-factor Givens trace certifies that the orthogonal factor is a Givens product. -/
lemma hasGivensQR_of_givensQRTrace
    {R : Type v} [Semiring R] [Neg R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : GivensQRTrace A) :
    HasGivensQR A := by
  exact hasStructuredQR_of_qrProductTrace hA

/--
The orthogonal and upper triangular factors of a Givens product trace give a QR
factorization.
-/
lemma hasQR_of_givensQRTrace
    {R : Type v} [Semiring R] [Neg R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : GivensQRTrace A) :
    HasQR A := by
  exact hasQR_of_qrProductTrace hA

/-- Simultaneous reindexing of rows and columns preserves the embedded Givens matrix predicate. -/
lemma isGivensMatrix_reindex
    {R : Type v} [Semiring R] [Neg R]
    {α β : Type u}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β)
    {Q : Matrix α α R}
    (hQ : IsGivensMatrix Q) :
    IsGivensMatrix (Matrix.reindex e e Q) := by
  rcases hQ with ⟨γ, _, _, eQ, c, s, hcs, rfl⟩
  refine ⟨γ, inferInstance, inferInstance, e.symm.trans eQ, c, s, hcs, ?_⟩
  simp [givensEmbeddedMatrix]

/-- Simultaneous reindexing of rows and columns preserves the Givens product predicate. -/
lemma isGivensProduct_reindex
    {R : Type v} [Semiring R] [Neg R]
    {α β : Type u}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β)
    {Q : Matrix α α R}
    (hQ : IsGivensProduct Q) :
    IsGivensProduct (Matrix.reindex e e Q) := by
  exact isProductOf_map
    (fun M => IsGivensMatrix M)
    (fun M => IsGivensMatrix M)
    (f := fun M => Matrix.reindex e e M)
    (by simp)
    (by
      intro A B
      simp [Matrix.submatrix_mul_equiv])
    (by
      intro M hM
      exact isGivensMatrix_reindex (e := e) hM)
    hQ

/--
Extend the coordinate equivalence `e` by placing the new singleton index in the complement
of the rotation pair.
-/
noncomputable def givensLiftEquiv
    {β γ : Type u}
    [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (e : β ≃ (Unit ⊕ Unit) ⊕ γ) :
    Unit ⊕ₗ β ≃ (Unit ⊕ Unit) ⊕ (Unit ⊕ γ) where
  toFun
    | Sum.inl u => Sum.inr (Sum.inl u)
    | Sum.inr b =>
        match e b with
        | Sum.inl uv => Sum.inl uv
        | Sum.inr g => Sum.inr (Sum.inr g)
  invFun
    | Sum.inl uv => Sum.inr (e.symm (Sum.inl uv))
    | Sum.inr (Sum.inl u) => Sum.inl u
    | Sum.inr (Sum.inr g) => Sum.inr (e.symm (Sum.inr g))
  left_inv := by
    intro x
    rcases x with (_ | b)
    · rfl
    · cases h : e b with
      | inl uv =>
          have hs : e.symm (Sum.inl uv) = b := by
            simpa using (congrArg e.symm h).symm
          simp [h, hs] <;> rfl
      | inr g =>
          have hs : e.symm (Sum.inr g) = b := by
            simpa using (congrArg e.symm h).symm
          simp [h, hs] <;> rfl
  right_inv := by
    intro x
    rcases x with (_ | x)
    · simp
    · rcases x with (_ | g)
      · rfl
      · simp

/--
Adjoining a singleton identity block to an embedded Givens block gives the same rotation on
the extended index type via `givensLiftEquiv`.
-/
lemma blockDiag_one_givensEmbeddedMatrix
    {R : Type v} [Semiring R] [Neg R]
    {β γ : Type u}
    [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (e : β ≃ (Unit ⊕ Unit) ⊕ γ) (c s : R) :
    (fromBlocks (1 : Matrix Unit Unit R) 0 0 (givensEmbeddedMatrix e c s) :
        Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R) =
      givensEmbeddedMatrix (givensLiftEquiv e) c s := by
  ext i j
  change _ = (givensEmbeddedBlockMatrix (Unit ⊕ γ) c s) (givensLiftEquiv e i) (givensLiftEquiv e j)
  rcases i with (⟨⟩ | i) <;> rcases j with (⟨⟩ | j)
  · simp [givensEmbeddedMatrix, givensLiftEquiv, givensEmbeddedBlockMatrix, Matrix.one_apply] <;> rfl
  · cases h : e j with
    | inl uv =>
        simp [givensEmbeddedMatrix, givensLiftEquiv, givensEmbeddedBlockMatrix, Matrix.one_apply, h] <;> rfl
    | inr g =>
        simp [givensEmbeddedMatrix, givensLiftEquiv, givensEmbeddedBlockMatrix, Matrix.one_apply, h] <;> rfl
  · cases h : e i with
    | inl uv =>
        simp [givensEmbeddedMatrix, givensLiftEquiv, givensEmbeddedBlockMatrix, Matrix.one_apply, h] <;> rfl
    | inr g =>
        simp [givensEmbeddedMatrix, givensLiftEquiv, givensEmbeddedBlockMatrix, Matrix.one_apply, h] <;> rfl
  · cases hi : e i <;> cases hj : e j <;>
      simp [givensEmbeddedMatrix, givensLiftEquiv, givensEmbeddedBlockMatrix, Matrix.one_apply, hi, hj] <;> rfl

/-- Adjoining a singleton identity block to a Givens matrix gives an embedded Givens matrix. -/
lemma isGivensMatrix_blockDiag_one
    {R : Type v} [Semiring R] [Neg R]
    {β : Type u} [Fintype β] [DecidableEq β]
    {Q : Matrix β β R} (hQ : IsGivensMatrix Q) :
    IsGivensMatrix
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 Q : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R) := by
  rcases hQ with ⟨γ, _, _, e, c, s, hcs, rfl⟩
  refine ⟨Unit ⊕ γ, inferInstance, inferInstance, givensLiftEquiv e, c, s, hcs, ?_⟩
  exact blockDiag_one_givensEmbeddedMatrix (e := e) c s

/-- Adjoining a singleton identity block to a Givens product gives a Givens product. -/
lemma isGivensProduct_blockDiag_one
    {R : Type v} [Semiring R] [Neg R]
    {β : Type u} [Fintype β] [DecidableEq β]
    {Q : Matrix β β R} (hQ : IsGivensProduct Q) :
    IsGivensProduct
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 Q : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R) := by
  exact isProductOf_map
    (fun M : Matrix β β R => IsGivensMatrix M)
    (fun M : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R => IsGivensMatrix M)
    (f := fun M => fromBlocks (1 : Matrix Unit Unit R) 0 0 M)
    Matrix.fromBlocks_one
    (by
      intro A B
      have hPlain : fromBlocks (1 : Matrix Unit Unit R) 0 0 (A * B) =
          fromBlocks (1 : Matrix Unit Unit R) 0 0 A *
            fromBlocks (1 : Matrix Unit Unit R) 0 0 B := by
        simp [Matrix.fromBlocks_multiply]
      exact hPlain)
    (by
      intro M hM
      exact isGivensMatrix_blockDiag_one (β := β) hM)
    hQ

section RecursiveStrong

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]

/--
If the first column of `A` vanishes below the head, a Givens QR factorization of its
trailing principal submatrix lifts to one of `A` by adjoining a singleton identity block to
the orthogonal tail factor.
-/
theorem givensQRReady_headTailSubmatrixLift
    {R : Type v} [Semiring R] [Neg R]
    (A : Matrix ι ι R)
    (hA : QRReady ι A)
    (hP :
      HasGivensQR
        (A.submatrix
          (fun i : QRTailIdx ι => headTailEquiv.symm (Sum.inr i))
          (fun j : QRTailIdx ι => headTailEquiv.symm (Sum.inr j)))) :
    HasGivensQR A := by
  classical
  let e : ι ≃ Unit ⊕ₗ QRTailIdx ι := headTailLexEquiv (α := ι)
  let Ablk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R := Matrix.reindex e e A
  have hSlice :
      A.submatrix
          (fun i : QRTailIdx ι => headTailEquiv.symm (Sum.inr i))
          (fun j : QRTailIdx ι => headTailEquiv.symm (Sum.inr j)) =
        Ablk.toBlocks₂₂ := by
    simpa [Ablk, e] using qr_headTailSlice_eq_tailBlock A
  have hA21 : Ablk.toBlocks₂₁ = 0 := by
    exact hA
  rcases (show HasGivensQR Ablk.toBlocks₂₂ by rwa [hSlice] at hP) with
    ⟨Q', R', hQprod', hQorth', hR', hEq'⟩
  let Qblk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 Q'
  let Rblk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R :=
    fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 R'
  have hEqA :
      A =
        (Matrix.reindex e.symm e.symm Qblk) *
        (Matrix.reindex e.symm e.symm Rblk) := by
    simpa [Qblk, Rblk, Ablk, e] using
      (MatDecompFormal.Components.lift_two_factor_from_zero_block21
        (A := A)
        (e := e)
        (subF₁ := Q')
        (subF₂ := R')
        hA21 hEq')
  refine ⟨Matrix.reindex e.symm e.symm Qblk, Matrix.reindex e.symm e.symm Rblk, ?_, ?_, ?_, hEqA⟩
  · exact isGivensProduct_reindex (e := e.symm) (isGivensProduct_blockDiag_one hQprod')
  · exact
      (isOrthogonalMatrix_reindex (e := e.symm) (Q := Qblk)).1
        (isOrthogonalMatrix_blockDiag_one hQorth')
  · have hRblk : IsUpperTriangular Rblk := by
      rw [show Rblk = (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 R' :
        Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R) by rfl]
      have hUpper := hR'
      dsimp [IsUpperTriangular, BlockTriangular] at hUpper ⊢
      intro i j hij
      rcases i with (⟨⟩ | i)
      · rcases j with (⟨⟩ | j)
        · exact (lt_irrefl () (Sum.Lex.inl_lt_inl_iff.mp hij)).elim
        · exfalso
          exact Sum.Lex.not_inr_lt_inl hij
      · rcases j with (⟨⟩ | j)
        · rfl
        · exact hUpper (Sum.Lex.inr_lt_inr_iff.mp hij)
    have hRreindexed :
        IsUpperTriangular ((Matrix.reindex e e) (Matrix.reindex e.symm e.symm Rblk)) := by
      simpa using hRblk
    exact
      (isUpperTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := Matrix.reindex e.symm e.symm Rblk)).2 hRreindexed

end RecursiveStrong

/-- The Givens QR factorization predicate on the square-matrix universe. -/
def GivensQR_P {R : Type v} [Semiring R] [Neg R] (x : SquareUniverse R) : Prop :=
  HasGivensQR x.A

/--
The Givens QR factorization predicate on positive-dimensional square matrices in the
square-matrix universe.
-/
def GivensQR_P_sub {R : Type v} [Semiring R] [Neg R] (x_sub : PosSquareUniverse R) : Prop :=
  HasGivensQR x_sub.1.A

/--
The positive-dimensional predicate agrees with the square-universe predicate on the
underlying matrix.
-/
@[simp] theorem givensQR_P_compat {R : Type v} [Semiring R] [Neg R] (x_sub : PosSquareUniverse R) :
    GivensQR_P_sub x_sub ↔ GivensQR_P (x_sub : SquareUniverse R) :=
  Iff.rfl

/--
If `x` has no positive-dimensional representative or its dimension is at most
`squareSubtypeμBase`, its matrix has a Givens QR factorization with identity orthogonal
factor.
-/
theorem givensQR_base_univ {R : Type v} [Semiring R] [Neg R] (x : SquareUniverse R) :
    ((∀ (x_sub : PosSquareUniverse R), (x_sub : SquareUniverse R) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      GivensQR_P x := by
  intro hx
  have h_zero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  have hsub : Subsingleton x.ι := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [h_zero]
    exact Nat.zero_le 1)
  exact @base_givensQR_subsingleton _ _ _ _ _ _ _ hsub x.A

/--
The first-column preparation from `coeff`, given that its full sweep zeros the first column
below the head and that its multiplier and transpose are orthogonal Givens products.
-/
noncomputable def qrGivensTransformStrongCS
    {R : Type v} [CommSemiring R] [Neg R]
    (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (coeff : QRTailIdx ι → Matrix ι ι R → R × R)
    (horth : ∀ A : Matrix ι ι R,
      IsOrthogonalMatrix (qrGivensSweepQCS coeff (qrGivensTailList ι) A))
    (hprod : ∀ A : Matrix ι ι R,
      IsGivensProduct (qrGivensSweepQCS coeff (qrGivensTailList ι) A))
    (hprodT : ∀ A : Matrix ι ι R,
      IsGivensProduct (qrGivensSweepQCS coeff (qrGivensTailList ι) A)ᵀ)
    (horthT : ∀ A : Matrix ι ι R,
      IsOrthogonalMatrix (qrGivensSweepQCS coeff (qrGivensTailList ι) A)ᵀ)
    (hready : ∀ A : Matrix ι ι R,
      QRReady ι (qrGivensSweepQCS coeff (qrGivensTailList ι) A * A)) :
    MatDecompFormal.Abstractions.Transformation (Matrix ι ι R) where
  T := { Q : Matrix ι ι R //
    IsOrthogonalMatrix Q ∧ IsGivensProduct Q ∧ IsGivensProduct Qᵀ ∧ IsOrthogonalMatrix Qᵀ }
  Goal := QRReady ι
  decGoal := by infer_instance
  apply := fun Q A => Q.1 * A
  find := fun A _ =>
    ⟨qrGivensSweepQCS coeff (qrGivensTailList ι) A,
      ⟨horth A, hprod A, hprodT A, horthT A⟩⟩
  find_spec := by
    intro A _hA
    exact hready A

/--
Real first-column preparation by a sweep whose multiplier and transpose are orthogonal
Givens products.
-/
noncomputable def qrGivensTransformStrong
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    MatDecompFormal.Abstractions.Transformation (Matrix ι ι ℝ) :=
  qrGivensTransformStrongCS ι qrGivensCoeff
    (fun A => isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A)
    (fun A => by simpa [qrGivensSweepQ] using
      qrGivensSweepQ_isGivensProduct (qrGivensTailList ι) A)
    (fun A => by
      simpa [qrGivensSweepQ] using
        isGivensProduct_transpose (qrGivensSweepQ_isGivensProduct (qrGivensTailList ι) A))
    (fun A => by
      exact isOrthogonalMatrix_transpose
        (isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A))
    (fun A => by simpa [qrGivensSweepQ] using qrGivensSweep_ready A)

/--
Pair a full sweep that zeros the first column below the head with trailing principal
submatrix reduction, assuming the multiplier and its transpose are orthogonal Givens
products.
-/
noncomputable def qrGivensStrategyCoreStrongCS
    {R : Type v} [CommSemiring R] [Neg R]
    (coeff :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        QRTailIdx ι → Matrix ι ι R → R × R)
    (horth :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A))
    (hprod :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsGivensProduct (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A))
    (hprodT :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsGivensProduct (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A)ᵀ)
    (horthT :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A)ᵀ)
    (hready :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          QRReady ι (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A * A)) :
    SquareStrategyCore R where
  SliceIdx := fun {ι} fι dι oι nι => @QRTailIdx ι fι oι nι
  sliceFintype := by
    intro ι fι dι oι nι
    infer_instance
  sliceDecEq := by
    intro ι fι dι oι nι
    infer_instance
  sliceLinearOrder := by
    intro ι fι dι oι nι
    infer_instance
  strategy := by
    intro ι fι dι oι nι
    refine
      { transform := qrGivensTransformStrongCS ι (coeff ι) (horth ι) (hprod ι) (hprodT ι) (horthT ι) (hready ι)
        reduction := qrHeadTailSubmatrixReduction ι
        goal_is_sliceable := by
          funext A
          rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (QRTailIdx ι)
        μ_mono := ?_
        slice_progress := ?_ }
    · intro A t
      simp
    · intro A hA
      have hlt : Fintype.card (QRTailIdx ι) < Fintype.card ι := by
        simpa [QRTailIdx] using
          (Fintype.card_subtype_lt
            (p := fun a : ι => a ≠ headElem (α := ι))
            (x := headElem (α := ι))
            (by simp))
      simpa using hlt
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

/--
The real Givens QR strategy that prepares the first column with an orthogonal Givens product
and reduces to a smaller trailing principal submatrix.
-/
noncomputable def qrGivensStrategyCoreStrong : SquareStrategyCore ℝ :=
  qrGivensStrategyCoreStrongCS
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] =>
      qrGivensCoeff)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A =>
      isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using qrGivensSweepQ_isGivensProduct (qrGivensTailList ι) A)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using
        isGivensProduct_transpose (qrGivensSweepQ_isGivensProduct (qrGivensTailList ι) A))
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      exact isOrthogonalMatrix_transpose
        (isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A))
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using qrGivensSweep_ready A)

/--
Givens QR transport and tail lifting for a policy whose full sweep zeros the first column
below the head and whose multiplier and transpose are orthogonal Givens products.
-/
noncomputable def qr_givens_strategy_proof_strongCS
    {R : Type v} [CommSemiring R] [Neg R]
    (coeff :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        QRTailIdx ι → Matrix ι ι R → R × R)
    (horth :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A))
    (hprod :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsGivensProduct (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A))
    (hprodT :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsGivensProduct (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A)ᵀ)
    (horthT :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          IsOrthogonalMatrix (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A)ᵀ)
    (hready :
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        ∀ A : Matrix ι ι R,
          QRReady ι (qrGivensSweepQCS (coeff ι) (qrGivensTailList ι) A * A)) :
    SquareStrategyProofData R GivensQR_P
      (qrGivensStrategyCoreStrongCS coeff horth hprod hprodT horthT hready) where
  transport := by
    intro ι fι dι oι nι A B hBA hP
    rcases hBA with rfl | ⟨t, rfl⟩
    · exact hP
    · exact givens_transport_of_orthogonal_left_of_transpose t.1 A
        t.2.2.2.1 t.2.1 t.2.2.2.2 hP
  lift := by
    intro ι fι dι oι nι A hA hP
    exact givensQRReady_headTailSubmatrixLift A hA hP

/--
Transport Givens QR back through the real sweep and lift Givens QR from the trailing
principal submatrix of a QR-ready matrix.
-/
noncomputable def qr_givens_strategy_proof_strong :=
  qr_givens_strategy_proof_strongCS
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] =>
      qrGivensCoeff)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A =>
      isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using qrGivensSweepQ_isGivensProduct (qrGivensTailList ι) A)
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using
        isGivensProduct_transpose (qrGivensSweepQ_isGivensProduct (qrGivensTailList ι) A))
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      exact isOrthogonalMatrix_transpose
        (isOrthogonalMatrix_qrGivensSweepQ (qrGivensTailList ι) A))
    (fun (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] A => by
      simpa [qrGivensSweepQ] using qrGivensSweep_ready A)

/--
The real Givens preparation and trailing submatrix reduction together with transport and
lifting laws that preserve the Givens product constraint.
-/
noncomputable def qr_givens_strategy_data_strong : SquareStrategyData ℝ GivensQR_P :=
  mkSquareStrategyData
    qrGivensStrategyCoreStrong
    qr_givens_strategy_proof_strong

/--
The induction driver for Givens product QR, combining the zero-dimensional identity
factorization with real Givens sweeps and trailing submatrix reduction.
-/
noncomputable def qr_givens_framework_inst_strong : SquareSubtypeInductionInstance ℝ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    GivensQR_P
    givensQR_base_univ
    qr_givens_strategy_data_strong

/--
Every real square matrix on a finite linearly ordered index type with decidable equality has
a QR factorization whose orthogonal factor is a Givens product.
-/
theorem exists_qr_decomposition_givens
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : HasGivensQR A :=
  SquareSubtypeInductionInstance.prove_for_matrix (inst := qr_givens_framework_inst_strong) A

/--
Every real square matrix on a finite linearly ordered index type with decidable equality
factors as an orthogonal Givens product times an upper triangular matrix.
-/
theorem exists_givens_product_qr
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : HasGivensProductQR A :=
  exists_qr_decomposition_givens A

/--
Every real square matrix on a finite linearly ordered index type with decidable equality
admits a QR factorization with an ordered list of rotations whose product equals the final
orthogonal factor.
-/
theorem exists_givens_qr_with_product_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : GivensQRTrace A :=
  givensQRTrace_of_hasGivensQR
    (exists_qr_decomposition_givens A)

/--
For each real square matrix on a finite linearly ordered index type with decidable equality,
there is a QR factorization whose final orthogonal factor is the product of a list of
embedded Givens matrices.
-/
theorem exists_givens_qr_with_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : GivensQRTrace A :=
  exists_givens_qr_with_product_trace A

/--
Ordinary QR existence for real square matrices on finite linearly ordered index types with
decidable equality follows by retaining the factors of Givens product QR.
-/
theorem exists_qr_decomposition_givens_hasQR
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) : HasQR A := by
  exact hasQR_of_hasGivensQR (exists_qr_decomposition_givens A)

end StrongVariant

end Sweep

section ComplexSweep

/-- The Euclidean norm of the complex coordinate pair (a, b). -/
noncomputable def complexGivensRadius (a b : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq a + Complex.normSq b)

/-- The square of the radius is the sum of the squared norms of the coordinates. -/
lemma complexGivensRadius_sq (a b : ℂ) :
    complexGivensRadius a b ^ 2 = Complex.normSq a + Complex.normSq b := by
  unfold complexGivensRadius
  exact Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b))

/-- If the radius vanishes, both complex coordinates vanish. -/
lemma complexGivensRadius_eq_zero_imp (a b : ℂ)
    (h : complexGivensRadius a b = 0) :
    a = 0 ∧ b = 0 := by
  have hs : Complex.normSq a + Complex.normSq b = 0 := by
    have hsq : complexGivensRadius a b ^ 2 = 0 := by simp [h]
    rwa [complexGivensRadius_sq] at hsq
  have ha0 : Complex.normSq a = 0 := by
    nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
  have hb0 : Complex.normSq b = 0 := by
    nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
  exact ⟨Complex.normSq_eq_zero.mp ha0, Complex.normSq_eq_zero.mp hb0⟩

/-- The first coefficient is the conjugate of a divided by the radius, with value one at zero radius. -/
noncomputable def complexGivensC (a b : ℂ) : ℂ :=
  if _h : complexGivensRadius a b = 0 then 1
  else star a / (complexGivensRadius a b : ℂ)

/-- The second coefficient is the conjugate of b divided by the radius, with value zero at zero radius. -/
noncomputable def complexGivensS (a b : ℂ) : ℂ :=
  if _h : complexGivensRadius a b = 0 then 0
  else star b / (complexGivensRadius a b : ℂ)

/-- The squared norms of the two complex Givens coefficients sum to one. -/
lemma complexGivens_norm (a b : ℂ) :
    star (complexGivensC a b) * complexGivensC a b +
      star (complexGivensS a b) * complexGivensS a b = 1 := by
  by_cases h : complexGivensRadius a b = 0
  · simp [complexGivensC, complexGivensS, h]
  · have hc : complexGivensC a b = star a / (complexGivensRadius a b : ℂ) := by
      simp [complexGivensC, h]
    have hs : complexGivensS a b = star b / (complexGivensRadius a b : ℂ) := by
      simp [complexGivensS, h]
    rw [hc, hs]
    have hrC : (complexGivensRadius a b : ℂ) ≠ 0 := by exact_mod_cast h
    have hsqC : (complexGivensRadius a b : ℂ) ^ 2 =
        ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
      exact_mod_cast complexGivensRadius_sq a b
    calc
      star (star a / (complexGivensRadius a b : ℂ)) *
            (star a / (complexGivensRadius a b : ℂ)) +
          star (star b / (complexGivensRadius a b : ℂ)) *
            (star b / (complexGivensRadius a b : ℂ))
          = ((Complex.normSq a : ℂ) + (Complex.normSq b : ℂ)) /
              ((complexGivensRadius a b : ℂ) ^ 2) := by
            simp [Complex.conj_ofReal, Complex.normSq_eq_conj_mul_self,
              div_eq_mul_inv]
            ring
      _ = 1 := by
            rw [hsqC]
            have hden :
                (((Complex.normSq a + Complex.normSq b : ℝ) : ℂ)) ≠ 0 := by
              rw [← hsqC]
              exact pow_ne_zero 2 hrC
            field_simp [hden]
            norm_num

/-- The second row of the complex Givens rotation sends the pair (a, b) to zero. -/
lemma complexGivens_annihilate_second (a b : ℂ) :
    -(star (complexGivensS a b)) * a + star (complexGivensC a b) * b = 0 := by
  by_cases h : complexGivensRadius a b = 0
  · rcases complexGivensRadius_eq_zero_imp a b h with ⟨ha, hb⟩
    simp [complexGivensC, complexGivensS, ha, hb]
  · have hc : complexGivensC a b = star a / (complexGivensRadius a b : ℂ) := by
      simp [complexGivensC, h]
    have hs : complexGivensS a b = star b / (complexGivensRadius a b : ℂ) := by
      simp [complexGivensS, h]
    rw [hc, hs]
    simp [Complex.conj_ofReal, div_eq_mul_inv]
    ring

/-- The two-coordinate complex Givens block has rows (c, s) and (-star s, star c). -/
noncomputable def complexGivens2x2CS (c s : ℂ) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  fromBlocks
    (Matrix.of fun _ _ : Unit ↦ c)
    (Matrix.of fun _ _ : Unit ↦ s)
    (Matrix.of fun _ _ : Unit ↦ -star s)
    (Matrix.of fun _ _ : Unit ↦ star c)

/-- The two-coordinate block is unitary when the squared norms of its coefficients sum to one. -/
lemma isUnitaryMatrix_complexGivens2x2CS (c s : ℂ)
    (hcs : star c * c + star s * s = 1) :
    IsUnitaryMatrix (complexGivens2x2CS c s) := by
  have h₁ : star c * c + s * star s = 1 := by
    calc
      star c * c + s * star s = star c * c + star s * s := by ring
      _ = 1 := hcs
  have h₂ : star s * s + c * star c = 1 := by
    calc
      star s * s + c * star c = star c * c + star s * s := by ring
      _ = 1 := hcs
  have h₃ : c * star c + s * star s = 1 := by
    calc
      c * star c + s * star s = star c * c + star s * s := by ring
      _ = 1 := hcs
  have h₄ : star s * s + star c * c = 1 := by
    calc
      star s * s + star c * c = star c * c + star s * s := by ring
      _ = 1 := hcs
  constructor
  · ext i j
    rcases i with (_ | _) <;> rcases j with (_ | _)
    · simpa [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type] using h₁
    · simp [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type]
      ring
    · simp [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type]
      ring
    · simpa [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type] using h₂
  · ext i j
    rcases i with (_ | _) <;> rcases j with (_ | _)
    · simpa [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type] using h₃
    · simp [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type]
      ring
    · simp [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type]
      ring
    · simpa [complexGivens2x2CS, Matrix.mul_apply, Fintype.sum_sum_type] using h₄

/-- Extend the two-coordinate complex Givens block by the identity on the complementary indices. -/
noncomputable def complexGivensEmbeddedBlockMatrix
    (γ : Type u) [Fintype γ] [DecidableEq γ] (c s : ℂ) :
    Matrix ((Unit ⊕ Unit) ⊕ γ) ((Unit ⊕ Unit) ⊕ γ) ℂ :=
  fromBlocks (complexGivens2x2CS c s) 0 0 1

/-- Reindex the identity-extended Givens block along the coordinate equivalence e. -/
noncomputable def complexGivensEmbeddedMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {γ : Type u} [Fintype γ] [DecidableEq γ]
    (e : ι ≃ (Unit ⊕ Unit) ⊕ γ) (c s : ℂ) :
    Matrix ι ι ℂ :=
  Matrix.reindex e.symm e.symm (complexGivensEmbeddedBlockMatrix γ c s)

/-- Adjoining an identity block to a normalized complex Givens block yields a unitary matrix. -/
lemma isUnitaryMatrix_complexGivensEmbeddedBlockMatrix
    {γ : Type u} [Fintype γ] [DecidableEq γ] (c s : ℂ)
    (hcs : star c * c + star s * s = 1) :
    IsUnitaryMatrix (complexGivensEmbeddedBlockMatrix γ c s) := by
  have h2 := isUnitaryMatrix_complexGivens2x2CS c s hcs
  constructor
  · change
      (fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ))ᴴ *
        fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ) = 1
    calc
      (fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ))ᴴ *
        fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ)
          = fromBlocks ((complexGivens2x2CS c s)ᴴ * complexGivens2x2CS c s)
              0 0 (1 : Matrix γ γ ℂ) := by
            simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      _ = fromBlocks (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) 0 0
              (1 : Matrix γ γ ℂ) := by rw [h2.1]
      _ = 1 := Matrix.fromBlocks_one
  · change
      fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ) *
        (fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ))ᴴ = 1
    calc
      fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ) *
        (fromBlocks (complexGivens2x2CS c s) 0 0
          (1 : Matrix γ γ ℂ))ᴴ
          = fromBlocks (complexGivens2x2CS c s * (complexGivens2x2CS c s)ᴴ)
              0 0 (1 : Matrix γ γ ℂ) := by
            simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      _ = fromBlocks (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) 0 0
              (1 : Matrix γ γ ℂ) := by rw [h2.2]
      _ = 1 := Matrix.fromBlocks_one

/-- The reindexed complex Givens block is unitary for normalized coefficients. -/
lemma isUnitaryMatrix_complexGivensEmbeddedMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {γ : Type u} [Fintype γ] [DecidableEq γ]
    (e : ι ≃ (Unit ⊕ Unit) ⊕ γ) (c s : ℂ)
    (hcs : star c * c + star s * s = 1) :
    IsUnitaryMatrix (complexGivensEmbeddedMatrix e c s) := by
  simpa [complexGivensEmbeddedMatrix] using
    isUnitaryMatrix_reindex e.symm
      (isUnitaryMatrix_complexGivensEmbeddedBlockMatrix c s hcs)

/-- Apply the complex Givens block to the least index and the tail index i, fixing the other coordinates. -/
noncomputable def complexGivensPairMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (c s : ℂ) : Matrix ι ι ℂ :=
  complexGivensEmbeddedMatrix (givensPairEquiv i) c s

/--
Concrete complex Givens matrix predicate.

A matrix satisfies this predicate if it is an embedded rotation of the least index
and a tail index, with coefficients whose squared norms sum to one. It specifies
the individual factors in ordered products of complex Givens rotations.
-/
def IsComplexGivensMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [hne : Nonempty ι]
    (Q : Matrix ι ι ℂ) : Prop :=
  ∃ i : QRTailIdx ι, ∃ c s : ℂ,
    star c * c + star s * s = 1 ∧
      Q = complexGivensPairMatrix i c s

/-- The rotation on the least index and i is unitary for normalized coefficients. -/
lemma isUnitaryMatrix_complexGivensPairMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (c s : ℂ)
    (hcs : star c * c + star s * s = 1) :
    IsUnitaryMatrix (complexGivensPairMatrix i c s) :=
  isUnitaryMatrix_complexGivensEmbeddedMatrix (givensPairEquiv i) c s hcs

/-- The embedded pair matrix with normalized coefficients is a complex Givens matrix. -/
theorem complexGivensPairMatrix_isComplexGivensMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (c s : ℂ)
    (hcs : star c * c + star s * s = 1) :
    IsComplexGivensMatrix (complexGivensPairMatrix i c s) :=
  ⟨i, c, s, hcs, rfl⟩

/-- Every normalized embedded complex Givens matrix is unitary. -/
theorem isUnitaryMatrix_of_isComplexGivensMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {Q : Matrix ι ι ℂ} :
    IsComplexGivensMatrix Q → IsUnitaryMatrix Q := by
  intro hQ
  rcases hQ with ⟨i, c, s, hcs, rfl⟩
  exact isUnitaryMatrix_complexGivensPairMatrix i c s hcs

/-- The adjoint of the two-coordinate complex Givens block has coefficients (star c, -s). -/
lemma complexGivens2x2CS_conjTranspose (c s : ℂ) :
    (complexGivens2x2CS c s)ᴴ =
      complexGivens2x2CS (star c) (-s) := by
  ext i j
  all_goals rcases i with (_ | _)
  all_goals rcases j with (_ | _)
  all_goals simp [complexGivens2x2CS]

/-- The adjoint of the identity-extended block has coefficients (star c, -s). -/
lemma complexGivensEmbeddedBlockMatrix_conjTranspose
    {γ : Type u} [Fintype γ] [DecidableEq γ] (c s : ℂ) :
    (complexGivensEmbeddedBlockMatrix γ c s)ᴴ =
      complexGivensEmbeddedBlockMatrix γ (star c) (-s) := by
  change
    (fromBlocks (complexGivens2x2CS c s) 0 0
        (1 : Matrix γ γ ℂ))ᴴ =
      fromBlocks (complexGivens2x2CS (star c) (-s)) 0 0
        (1 : Matrix γ γ ℂ)
  rw [Matrix.fromBlocks_conjTranspose, complexGivens2x2CS_conjTranspose]
  simp

/-- The adjoint rotates the same pair of indices with coefficients (star c, -s). -/
lemma complexGivensPairMatrix_conjTranspose
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (c s : ℂ) :
    (complexGivensPairMatrix i c s)ᴴ =
      complexGivensPairMatrix i (star c) (-s) := by
  simp [complexGivensPairMatrix, complexGivensEmbeddedMatrix,
    complexGivensEmbeddedBlockMatrix_conjTranspose]

/-- The adjoint of a complex Givens matrix is a complex Givens matrix. -/
theorem isComplexGivensMatrix_conjTranspose
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {Q : Matrix ι ι ℂ} :
    IsComplexGivensMatrix Q → IsComplexGivensMatrix Qᴴ := by
  intro hQ
  rcases hQ with ⟨i, c, s, hcs, rfl⟩
  refine ⟨i, star c, -s, ?_, ?_⟩
  · calc
      star (star c) * star c + star (-s) * (-s)
          = star c * c + star s * s := by
            simp
            ring_nf
      _ = 1 := hcs
  · exact complexGivensPairMatrix_conjTranspose i c s

/-- In the least column, left multiplication updates row i by the
second row of the two-coordinate block acting on the two selected entries. -/
lemma complexGivensPairMatrix_mul_apply_target_head
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (c s : ℂ) (A : Matrix ι ι ℂ) :
    ((complexGivensPairMatrix i c s) * A) i.1 (headElem (α := ι)) =
      -star s * A (headElem (α := ι)) (headElem (α := ι)) +
        star c * A i.1 (headElem (α := ι)) := by
  let e := givensPairEquiv i
  let Ablk := Matrix.reindex e e A
  have hmul :
      (complexGivensPairMatrix i c s) * A =
        Matrix.reindex e.symm e.symm
          (complexGivensEmbeddedBlockMatrix (GivensRestIdx i) c s * Ablk) := by
    simpa [complexGivensPairMatrix, complexGivensEmbeddedMatrix,
      Ablk, e] using
      (Matrix.reindexLinearEquiv_mul ℂ ℂ e.symm e.symm e.symm
        (complexGivensEmbeddedBlockMatrix (GivensRestIdx i) c s) Ablk)
  have hentry := congrArg (fun M => M i.1 (headElem (α := ι))) hmul
  simpa [Ablk, e, complexGivensEmbeddedBlockMatrix, complexGivens2x2CS,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply] using hentry

/-- The rotation for i fixes the least-column entry in each tail row k ≠ i. -/
lemma complexGivensPairMatrix_mul_apply_other_head
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i k : QRTailIdx ι) (c s : ℂ) (A : Matrix ι ι ℂ) (hk : k ≠ i) :
    ((complexGivensPairMatrix i c s) * A) k.1 (headElem (α := ι)) =
      A k.1 (headElem (α := ι)) := by
  let e := givensPairEquiv i
  let Ablk := Matrix.reindex e e A
  let krest : GivensRestIdx i := ⟨k, hk⟩
  have hkrow : e k.1 = Sum.inr krest := by
    apply e.symm.injective
    simp [e, krest, givensPairEquiv, givensTailSplitEquiv]
  have hmul :
      (complexGivensPairMatrix i c s) * A =
        Matrix.reindex e.symm e.symm
          (complexGivensEmbeddedBlockMatrix (GivensRestIdx i) c s * Ablk) := by
    simpa [complexGivensPairMatrix, complexGivensEmbeddedMatrix,
      Ablk, e] using
      (Matrix.reindexLinearEquiv_mul ℂ ℂ e.symm e.symm e.symm
        (complexGivensEmbeddedBlockMatrix (GivensRestIdx i) c s) Ablk)
  have hentry := congrArg (fun M => M k.1 (headElem (α := ι))) hmul
  simpa [Ablk, e, krest, hkrow, complexGivensEmbeddedBlockMatrix,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.one_apply] using hentry

/-- Select coefficients from the least-row and i-row entries of the current least column. -/
noncomputable def complexGivensCoeff
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (A : Matrix ι ι ℂ) : ℂ × ℂ :=
  (complexGivensC (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))),
    complexGivensS (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι))))

/-- The selected coefficients have squared norms summing to one. -/
lemma complexGivensCoeff_norm
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (A : Matrix ι ι ℂ) :
    let cs := complexGivensCoeff i A
    star cs.1 * cs.1 + star cs.2 * cs.2 = 1 := by
  simpa [complexGivensCoeff] using
    complexGivens_norm
      (A (headElem (α := ι)) (headElem (α := ι)))
      (A i.1 (headElem (α := ι)))

/-- Rotating with the selected coefficients zeros the least-column entry in row i. -/
lemma complexGivensCoeff_zero
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (A : Matrix ι ι ℂ) :
    let cs := complexGivensCoeff i A
    ((complexGivensPairMatrix i cs.1 cs.2) * A) i.1 (headElem (α := ι)) = 0 := by
  dsimp [complexGivensCoeff]
  rw [complexGivensPairMatrix_mul_apply_target_head]
  exact complexGivens_annihilate_second
    (A (headElem (α := ι)) (headElem (α := ι)))
    (A i.1 (headElem (α := ι)))

/-- The rotation selected from the least-column entries is a normalized embedded Givens matrix. -/
lemma complexGivensCoeff_pair_isComplexGivensMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (i : QRTailIdx ι) (A : Matrix ι ι ℂ) :
    let cs := complexGivensCoeff i A
    IsComplexGivensMatrix (complexGivensPairMatrix i cs.1 cs.2) := by
  exact complexGivensPairMatrix_isComplexGivensMatrix i _ _
    (by simpa using complexGivensCoeff_norm i A)

/-- Sweep the listed tail rows in order, determining each rotation from the matrix
produced by the preceding steps. -/
noncomputable def complexGivensSweepMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    List (QRTailIdx ι) → Matrix ι ι ℂ → Matrix ι ι ℂ
  | [], A => A
  | i :: is, A =>
      let cs := complexGivensCoeff i A
      complexGivensSweepMatrix is ((complexGivensPairMatrix i cs.1 cs.2) * A)

/-- The accumulated left multiplier, with later rotations to the left of earlier rotations. -/
noncomputable def complexGivensSweepQ
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    List (QRTailIdx ι) → Matrix ι ι ℂ → Matrix ι ι ℂ
  | [], _ => 1
  | i :: is, A =>
      let cs := complexGivensCoeff i A
      let G := complexGivensPairMatrix i cs.1 cs.2
      let A' := G * A
      complexGivensSweepQ is A' * G

/-- Applying the accumulated multiplier to the original matrix gives the swept matrix. -/
lemma complexGivensSweepQ_mul_eq
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ),
      complexGivensSweepQ l A * A = complexGivensSweepMatrix l A
  | [], A => by simp [complexGivensSweepQ, complexGivensSweepMatrix]
  | i :: is, A => by
      simp [complexGivensSweepQ, complexGivensSweepMatrix,
        complexGivensSweepQ_mul_eq, Matrix.mul_assoc]

/-- The accumulated multiplier for any list of tail rows is unitary. -/
lemma complexGivensSweepQ_unitary
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ),
      IsUnitaryMatrix (complexGivensSweepQ l A)
  | [], A => by
      simpa [complexGivensSweepQ] using (isUnitaryMatrix_one : IsUnitaryMatrix (1 : Matrix ι ι ℂ))
  | i :: is, A => by
      simp only [complexGivensSweepQ]
      let cs := complexGivensCoeff i A
      let G := complexGivensPairMatrix i cs.1 cs.2
      let A' := G * A
      exact isUnitaryMatrix_mul
        (complexGivensSweepQ_unitary is A')
        (isUnitaryMatrix_complexGivensPairMatrix i cs.1 cs.2
          (by simpa [cs] using complexGivensCoeff_norm i A))

/-- The factors in left-to-right product order, with later rotations listed first. -/
noncomputable def complexGivensSweepSteps
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    List (QRTailIdx ι) → Matrix ι ι ℂ → List (Matrix ι ι ℂ)
  | [], _ => []
  | i :: is, A =>
      let cs := complexGivensCoeff i A
      let G := complexGivensPairMatrix i cs.1 cs.2
      let A' := G * A
      complexGivensSweepSteps is A' ++ [G]

/-- Every factor of the sweep is a normalized embedded complex Givens matrix. -/
lemma complexGivensSweepSteps_all
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ),
      ∀ M ∈ complexGivensSweepSteps l A, IsComplexGivensMatrix M
  | [], _A, M, hM => by
      cases hM
  | i :: is, A, M, hM => by
      simp only [complexGivensSweepSteps, List.mem_append, List.mem_singleton]
        at hM
      let cs := complexGivensCoeff i A
      let G := complexGivensPairMatrix i cs.1 cs.2
      let A' := G * A
      rcases hM with hM | hM
      · exact complexGivensSweepSteps_all is A' M hM
      · subst M
        exact complexGivensCoeff_pair_isComplexGivensMatrix i A

/-- The ordered product of sweep factors is the accumulated left multiplier. -/
lemma complexGivensSweepSteps_product
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ),
      matrixProduct (complexGivensSweepSteps l A) =
        complexGivensSweepQ l A
  | [], A => by
      simp [complexGivensSweepSteps, complexGivensSweepQ, matrixProduct]
  | i :: is, A => by
      let cs := complexGivensCoeff i A
      let G := complexGivensPairMatrix i cs.1 cs.2
      let A' := G * A
      calc
        matrixProduct (complexGivensSweepSteps (i :: is) A)
            = matrixProduct (complexGivensSweepSteps is A' ++ [G]) := by
              rfl
        _ = matrixProduct (complexGivensSweepSteps is A') * G :=
              matrixProduct_append_singleton _ _
        _ = complexGivensSweepQ is A' * G := by
              rw [complexGivensSweepSteps_product is A']
        _ = complexGivensSweepQ (i :: is) A := by
              simp [complexGivensSweepQ, cs, G, A']

/-- The factors of the adjoint multiplier, obtained by taking adjoints of the sweep factors
and reversing their product order. -/
noncomputable def complexGivensSweepAdjointSteps
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ) :
    List (Matrix ι ι ℂ) :=
  (complexGivensSweepSteps l A).map Matrix.conjTranspose |>.reverse

/-- Each reversed adjoint factor is a normalized embedded complex Givens matrix. -/
lemma complexGivensSweepAdjointSteps_all
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ) :
    ∀ M ∈ complexGivensSweepAdjointSteps l A, IsComplexGivensMatrix M := by
  intro M hM
  rw [complexGivensSweepAdjointSteps] at hM
  rcases List.mem_reverse.mp hM with hM
  rcases List.mem_map.mp hM with ⟨N, hN, rfl⟩
  exact isComplexGivensMatrix_conjTranspose
    (complexGivensSweepSteps_all l A N hN)

/-- The ordered product of reversed adjoint factors is the adjoint of the sweep multiplier. -/
lemma complexGivensSweepAdjointSteps_product
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ) :
    matrixProduct (complexGivensSweepAdjointSteps l A) =
      (complexGivensSweepQ l A)ᴴ := by
  rw [complexGivensSweepAdjointSteps,
    matrixProduct_conjTranspose_reverse,
    complexGivensSweepSteps_product l A]

/-- The sweep preserves the least-column entry in a tail row absent from its list. -/
lemma complexGivensSweepMatrix_preserves_head_of_not_mem
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ∀ (l : List (QRTailIdx ι)) (A : Matrix ι ι ℂ) {k : QRTailIdx ι},
      k ∉ l →
        complexGivensSweepMatrix l A k.1 (headElem (α := ι)) =
          A k.1 (headElem (α := ι))
  | [], A, k, _ => by simp [complexGivensSweepMatrix]
  | i :: is, A, k, hk => by
      have hk_ne : k ≠ i := by
        intro h
        exact hk (by simp [h])
      have hk_tail : k ∉ is := by
        intro hmem
        exact hk (by simp [hmem])
      let cs := complexGivensCoeff i A
      calc
        complexGivensSweepMatrix (i :: is) A k.1 (headElem (α := ι))
            = complexGivensSweepMatrix is ((complexGivensPairMatrix i cs.1 cs.2) * A)
                k.1 (headElem (α := ι)) := by simp [complexGivensSweepMatrix, cs]
        _ = ((complexGivensPairMatrix i cs.1 cs.2) * A) k.1 (headElem (α := ι)) :=
              complexGivensSweepMatrix_preserves_head_of_not_mem is
                ((complexGivensPairMatrix i cs.1 cs.2) * A) hk_tail
        _ = A k.1 (headElem (α := ι)) :=
              complexGivensPairMatrix_mul_apply_other_head i k cs.1 cs.2 A hk_ne

/-- A sweep over a duplicate-free list zeros the least-column entries in all listed rows. -/
lemma complexGivensSweepMatrix_zero_of_mem
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ∀ {l : List (QRTailIdx ι)} (_hnd : l.Nodup) (A : Matrix ι ι ℂ)
      {k : QRTailIdx ι},
      k ∈ l → complexGivensSweepMatrix l A k.1 (headElem (α := ι)) = 0
  | [], _hnd, A, k, hk => by cases hk
  | i :: is, hnd, A, k, hk => by
      rcases List.nodup_cons.mp hnd with ⟨hi_not_mem, hnd_tail⟩
      rcases List.mem_cons.mp hk with hk_head | hk_tail
      · subst hk_head
        let cs := complexGivensCoeff k A
        calc
          complexGivensSweepMatrix (k :: is) A k.1 (headElem (α := ι))
              = complexGivensSweepMatrix is ((complexGivensPairMatrix k cs.1 cs.2) * A)
                  k.1 (headElem (α := ι)) := by simp [complexGivensSweepMatrix, cs]
          _ = ((complexGivensPairMatrix k cs.1 cs.2) * A) k.1 (headElem (α := ι)) :=
                complexGivensSweepMatrix_preserves_head_of_not_mem is
                  ((complexGivensPairMatrix k cs.1 cs.2) * A) hi_not_mem
          _ = 0 := by simpa [cs] using complexGivensCoeff_zero k A
      · let cs := complexGivensCoeff i A
        calc
          complexGivensSweepMatrix (i :: is) A k.1 (headElem (α := ι))
              = complexGivensSweepMatrix is ((complexGivensPairMatrix i cs.1 cs.2) * A)
                  k.1 (headElem (α := ι)) := by simp [complexGivensSweepMatrix, cs]
          _ = 0 := complexGivensSweepMatrix_zero_of_mem hnd_tail
            ((complexGivensPairMatrix i cs.1 cs.2) * A) hk_tail

/-- Sweeping all tail rows zeros the least column below the least row, giving QR readiness. -/
lemma complexGivensSweep_ready
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    QRReady ι (complexGivensSweepQ (qrGivensTailList ι) A * A) := by
  rw [complexGivensSweepQ_mul_eq]
  ext i j
  cases j
  have hi_mem : i ∈ qrGivensTailList ι := by
    simp [qrGivensTailList]
  exact complexGivensSweepMatrix_zero_of_mem
    ((Finset.univ : Finset (QRTailIdx ι)).nodup_toList) A hi_mem

end ComplexSweep

end MatDecompFormal.Instances
