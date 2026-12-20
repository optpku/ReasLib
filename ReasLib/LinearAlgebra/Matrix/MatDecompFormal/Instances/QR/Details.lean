/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Universe
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.Schema
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The QR Factorization Schema

This module defines QR factorizations and tracks when the orthogonal factor is
a product of matrices satisfying a prescribed property.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Abstractions
open MatDecompFormal.Framework
open MatDecompFormal.Components.Properties

section Presentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [Semiring R]

/-- Over a semiring, `IsOrthogonalMatrix Q` means that the transpose is a left inverse
of `Q`, namely `Qᵀ * Q = 1`. -/
def IsOrthogonalMatrix (Q : Matrix ι ι R) : Prop :=
  Qᵀ * Q = 1

/-- The ordered matrix product of a list, computed left-to-right: `l[0] * l[1] * ⋯ * l[n-1]`. -/
noncomputable def matrixProduct (l : List (Matrix ι ι R)) : Matrix ι ι R :=
  l.foldl (fun acc M => acc * M) 1

/-- The left-fold matrix product agrees with the ordered list product `List.prod`. -/
lemma matrixProduct_eq_prod (l : List (Matrix ι ι R)) :
    matrixProduct l = l.prod := by
  have hfold :
      ∀ (l : List (Matrix ι ι R)) (A : Matrix ι ι R),
        List.foldl (fun acc M => acc * M) A l = A * l.prod := by
    intro l
    induction l with
    | nil =>
        intro A
        simp
    | cons M l ih =>
        intro A
        simp [ih, Matrix.mul_assoc]
  simpa [matrixProduct] using hfold l 1

/-- Appending a final matrix multiplies the ordered product by that matrix on the right. -/
lemma matrixProduct_append_singleton
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (G : Matrix ι ι ℂ) :
    matrixProduct (l ++ [G]) = matrixProduct l * G := by
  rw [matrixProduct_eq_prod, List.prod_append, List.prod_singleton,
    ← matrixProduct_eq_prod]

/-- The adjoint of an ordered complex matrix product is the product of the adjoint factors
in reverse order. -/
lemma matrixProduct_conjTranspose_reverse
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) :
    matrixProduct ((l.map Matrix.conjTranspose).reverse) =
      (matrixProduct l)ᴴ := by
  calc
    matrixProduct ((l.map Matrix.conjTranspose).reverse)
        = ((l.map Matrix.conjTranspose).reverse).prod := matrixProduct_eq_prod _
    _ = l.prodᴴ := by
        rw [← Matrix.conjTranspose_list_prod l]
    _ = (matrixProduct l)ᴴ := by
        rw [matrixProduct_eq_prod]

/-- `IsProductOf P Q` holds when `Q` is the left-to-right product of a finite list of matrices
each satisfying `P`. -/
def IsProductOf (P : Matrix ι ι R → Prop) (Q : Matrix ι ι R) : Prop :=
  ∃ l : List (Matrix ι ι R), (∀ M ∈ l, P M) ∧ matrixProduct l = Q

/-- The empty list realizes the identity matrix as a product of factors satisfying any `P`. -/
lemma isProductOf_one (P : Matrix ι ι R → Prop) :
    IsProductOf P (1 : Matrix ι ι R) := by
  refine ⟨[], ?_, ?_⟩
  · intro M hM
    cases hM
  · simp [matrixProduct]

/-- Concatenating two lists of factors satisfying `P` gives such a list for the product
of their matrices in the same order. -/
lemma isProductOf_mul (P : Matrix ι ι R → Prop)
    {Q₁ Q₂ : Matrix ι ι R}
    (hQ₁ : IsProductOf P Q₁)
    (hQ₂ : IsProductOf P Q₂) :
    IsProductOf P (Q₁ * Q₂) := by
  rcases hQ₁ with ⟨l₁, hl₁, rfl⟩
  rcases hQ₂ with ⟨l₂, hl₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · intro M hM
    rcases List.mem_append.mp hM with hM | hM
    · exact hl₁ M hM
    · exact hl₂ M hM
  · unfold matrixProduct
    rw [List.foldl_append]
    let Q0 : Matrix ι ι R := List.foldl (fun acc M => acc * M) 1 l₁
    have hfold : ∀ (l : List (Matrix ι ι R)) (A B : Matrix ι ι R),
        List.foldl (fun acc M => acc * M) (A * B) l =
          A * List.foldl (fun acc M => acc * M) B l := by
      intro l
      induction l with
      | nil => intro A B; simp
      | cons M l ih =>
          intro A B
          simp [ih, Matrix.mul_assoc]
    simpa [Q0] using hfold l₂ Q0 1

/-- If `f` preserves identity and multiplication and sends each factor satisfying `P`
to a factor satisfying `P'`, then it sends a product of the former to a product of the latter. -/
lemma isProductOf_map
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι R → Prop) (P' : Matrix κ κ R → Prop)
    (f : Matrix ι ι R → Matrix κ κ R)
    (h_one : f 1 = 1)
    (h_mul : ∀ A B, f (A * B) = f A * f B)
    (h_mem : ∀ M, P M → P' (f M))
    {Q : Matrix ι ι R}
    (hQ : IsProductOf P Q) :
    IsProductOf P' (f Q) := by
  rcases hQ with ⟨l, hl, hEq⟩
  refine ⟨l.map f, ?_, ?_⟩
  · intro M hM
    rcases List.mem_map.mp hM with ⟨N, hN, rfl⟩
    exact h_mem N (hl N hN)
  · subst hEq
    have hfold : ∀ (l : List (Matrix ι ι R)) (A : Matrix ι ι R),
        List.foldl (fun acc M => acc * M) (f A) (l.map f) =
          f (List.foldl (fun acc M => acc * M) A l) := by
      intro l
      induction l with
      | nil =>
          intro A
          simp
      | cons M l ih =>
          intro A
          rw [List.map, List.foldl]
          rw [← h_mul]
          exact ih (A * M)
    simpa [matrixProduct, h_one] using hfold l 1

/-- If `f` preserves identity and multiplication and sends each factor satisfying `P`
to an ordered product of factors satisfying `P'`, then the same holds for any ordered
product of factors satisfying `P`. -/
lemma isProductOf_map_to_product
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι R → Prop) (P' : Matrix κ κ R → Prop)
    (f : Matrix ι ι R → Matrix κ κ R)
    (h_one : f 1 = 1)
    (h_mul : ∀ A B, f (A * B) = f A * f B)
    (h_mem : ∀ M, P M → IsProductOf P' (f M))
    {Q : Matrix ι ι R}
    (hQ : IsProductOf P Q) :
    IsProductOf P' (f Q) := by
  rcases hQ with ⟨l, hl, hEq⟩
  subst Q
  induction l with
  | nil =>
      simpa [matrixProduct, h_one] using isProductOf_one P'
  | cons M l ih =>
      have hM : IsProductOf P' (f M) := h_mem M (hl M (by simp))
      have hl_tail : ∀ N ∈ l, P N := by
        intro N hN
        exact hl N (by simp [hN])
      have htail : IsProductOf P' (f (matrixProduct l)) := ih hl_tail
      have hprod : IsProductOf P' (f M * f (matrixProduct l)) :=
        isProductOf_mul P' hM htail
      simpa [matrixProduct_eq_prod, h_mul] using hprod

/-- The transpose of the identity matrix is a left inverse of the identity. -/
lemma isOrthogonalMatrix_one :
    IsOrthogonalMatrix (1 : Matrix ι ι R) := by
  simp [IsOrthogonalMatrix]

/-- The block diagonal matrix on a lexicographic sum has its transpose as a left
inverse whenever each diagonal block does. -/
lemma isOrthogonalMatrix_fromBlocks_diag
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Q₁ : Matrix α α R} {Q₂ : Matrix β β R}
    (hQ₁ : IsOrthogonalMatrix Q₁) (hQ₂ : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix
      (fromBlocks Q₁ 0 0 Q₂ : Matrix (α ⊕ₗ β) (α ⊕ₗ β) R) := by
  unfold IsOrthogonalMatrix at hQ₁ hQ₂ ⊢
  rw [Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, hQ₁, hQ₂, Matrix.fromBlocks_one]

/-- Adjoining a singleton identity block on the left of a lexicographic sum
preserves transpose-left orthogonality. -/
lemma isOrthogonalMatrix_blockDiag_one
    {β : Type*} [Fintype β] [DecidableEq β]
    {Q' : Matrix β β R} (hQ' : IsOrthogonalMatrix Q') :
    IsOrthogonalMatrix
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 Q' : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R) :=
  isOrthogonalMatrix_fromBlocks_diag (isOrthogonalMatrix_one (ι := Unit)) hQ'

/-- Simultaneous reindexing of rows and columns preserves and reflects the
condition that the transpose is a left inverse. -/
lemma isOrthogonalMatrix_reindex
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (Q : Matrix α α R) :
    IsOrthogonalMatrix Q ↔ IsOrthogonalMatrix (Q.reindex e e) := by
  constructor
  · intro hQ
    have h := congrArg (Matrix.reindex e e) hQ
    simpa [IsOrthogonalMatrix, Matrix.transpose_reindex, Matrix.submatrix_mul_equiv] using h
  · intro hQ
    have h := congrArg (Matrix.reindex e.symm e.symm) hQ
    simpa [IsOrthogonalMatrix, Matrix.transpose_reindex, Matrix.submatrix_mul_equiv] using h

/-- The QR decomposition schema: factors are `(Q, R')` where `Q` is orthogonal and `R'` is
upper triangular, with `A = Q * R'`. -/
def QR_Schema [LinearOrder ι] : DecompositionSchema ι ι R where
  Factors := Matrix ι ι R × Matrix ι ι R
  property := fun (Q, R') => IsOrthogonalMatrix Q ∧ IsUpperTriangular R'
  equation := fun A (Q, R') => A = Q * R'

/-- `HasQR A` holds when `A` admits a QR decomposition, i.e., has a witness in `QR_Schema`. -/
def HasQR [LinearOrder ι] (A : Matrix ι ι R) : Prop :=
  HasDecomposition QR_Schema A

/-- `HasStructuredQR QProp A` holds when `A = Q * R'` with `Q` satisfying both `QProp` and the
orthogonality condition, and `R'` upper triangular.  The additional predicate `QProp` carries
structural information about the orthogonal factor (e.g., it is a product of Givens rotations). -/
abbrev HasStructuredQR [LinearOrder ι]
    (QProp : Matrix ι ι R → Prop) (A : Matrix ι ι R) : Prop :=
  ∃ Q R', QProp Q ∧
    IsOrthogonalMatrix Q ∧
    IsUpperTriangular R' ∧
    A = Q * R'

/-- A structured QR factorization gives a QR factorization with the same two factors. -/
lemma hasQR_of_hasStructuredQR
    [LinearOrder ι]
    {QProp : Matrix ι ι R → Prop} {A : Matrix ι ι R}
    (hA : HasStructuredQR QProp A) :
    HasQR A := by
  rcases hA with ⟨Q, R', _hQprop, hQorth, hR, hEq⟩
  exact ⟨(Q, R'), ⟨hQorth, hR⟩, hEq⟩

/-- A product-level QR trace records a finite list of elementary factors satisfying
`StepProp` whose ordered product is the orthogonal factor in a QR factorization of `A`.
The trace implies `HasQR A` and imposes only product-level conditions, leaving
stepwise numerical pivot and stability properties unspecified. -/
def QRProductTrace [LinearOrder ι]
    (StepProp : Matrix ι ι R → Prop) (A : Matrix ι ι R) : Prop :=
  ∃ steps : List (Matrix ι ι R), ∃ Q R' : Matrix ι ι R,
    (∀ M ∈ steps, StepProp M) ∧
    matrixProduct steps = Q ∧
    IsOrthogonalMatrix Q ∧
    IsUpperTriangular R' ∧
    A = Q * R'

/-- A structured QR factorization whose orthogonal factor is an ordered product of
factors satisfying `StepProp` gives a product-level QR trace. -/
lemma qrProductTrace_of_hasStructuredQR
    [LinearOrder ι]
    {StepProp : Matrix ι ι R → Prop} {A : Matrix ι ι R}
    (hA : HasStructuredQR (IsProductOf StepProp) A) :
    QRProductTrace StepProp A := by
  rcases hA with ⟨Q, R', hQprod, hQorth, hR, hEq⟩
  rcases hQprod with ⟨steps, hsteps, hprod⟩
  exact ⟨steps, Q, R', hsteps, hprod, hQorth, hR, hEq⟩

/-- A product-level QR trace gives a structured QR factorization with the trace list
as the witness for `IsProductOf StepProp`. -/
lemma hasStructuredQR_of_qrProductTrace
    [LinearOrder ι]
    {StepProp : Matrix ι ι R → Prop} {A : Matrix ι ι R}
    (hA : QRProductTrace StepProp A) :
    HasStructuredQR (IsProductOf StepProp) A := by
  rcases hA with ⟨steps, Q, R', hsteps, hprod, hQorth, hR, hEq⟩
  exact ⟨Q, R', ⟨steps, hsteps, hprod⟩, hQorth, hR, hEq⟩

/-- A product-level QR trace gives a QR factorization by forgetting the factor list. -/
lemma hasQR_of_qrProductTrace
    [LinearOrder ι]
    {StepProp : Matrix ι ι R → Prop} {A : Matrix ι ι R}
    (hA : QRProductTrace StepProp A) :
    HasQR A :=
  hasQR_of_hasStructuredQR (hasStructuredQR_of_qrProductTrace hA)

/-- A square matrix with a zero-cardinality index type has a QR factorization with
factors `(1, x.A)`. -/
lemma base_qr_zero_dim_sq
    {x : SquareUniverse R} (h_zero : Fintype.card x.ι = 0) :
    HasQR x.A := by
  have hsub : Subsingleton x.ι := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [h_zero]
    exact Nat.zero_le 1)
  refine ⟨(1, x.A), ?_, ?_⟩
  · constructor
    · simp [IsOrthogonalMatrix]
    · exact @isUpperTriangular_of_subsingleton _ _ _ _ hsub x.A
  · change x.A = (1 : Matrix x.ι x.ι R) * x.A
    simp

/-- A square matrix `A` indexed by a subsingleton has a QR factorization with factors `(1, A)`. -/
lemma base_qr_subsingleton
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Subsingleton ι]
    (A : Matrix ι ι R) :
    HasQR A := by
  refine ⟨(1, A), ?_, ?_⟩
  · constructor
    · simp [IsOrthogonalMatrix]
    · exact isUpperTriangular_of_subsingleton A
  · change A = (1 : Matrix ι ι R) * A
    simp

end Presentation

section CommSemiringPresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommSemiring R]


/-- Over a commutative semiring, the transpose of a product of factors satisfying
a transpose-closed predicate `P` is the product of their transposes in reverse order. -/
lemma isProductOf_transpose
    (P : Matrix ι ι R → Prop)
    (h_mem : ∀ M, P M → P Mᵀ)
    {Q : Matrix ι ι R}
    (hQ : IsProductOf P Q) :
    IsProductOf P Qᵀ := by
  rcases hQ with ⟨l, hl, hEq⟩
  refine ⟨(l.map Matrix.transpose).reverse, ?_, ?_⟩
  · intro M hM
    rcases List.mem_reverse.mp hM with hM
    rcases List.mem_map.mp hM with ⟨N, hN, rfl⟩
    exact h_mem N (hl N hN)
  · calc
      matrixProduct ((l.map Matrix.transpose).reverse)
          = ((l.map Matrix.transpose).reverse).prod := matrixProduct_eq_prod _
      _ = (l.prod)ᵀ := by rw [← Matrix.transpose_list_prod]
      _ = Qᵀ := by rw [← hEq, matrixProduct_eq_prod]

/-- Over a commutative semiring, if each of two matrices has its transpose as a left
inverse, then so does their product. -/
lemma isOrthogonalMatrix_mul {Q₁ Q₂ : Matrix ι ι R}
    (hQ₁ : IsOrthogonalMatrix Q₁)
    (hQ₂ : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix (Q₁ * Q₂) := by
  calc
    (Q₁ * Q₂)ᵀ * (Q₁ * Q₂)
        = Q₂ᵀ * (Q₁ᵀ * Q₁) * Q₂ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q₂ᵀ * Q₂ := by rw [hQ₁]; simp
    _ = 1 := hQ₂

end CommSemiringPresentation

section CommRingPresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- Over a commutative ring, if `Qᵀ * Q = 1` then `Qᵀ` is also orthogonal. -/
lemma isOrthogonalMatrix_transpose {Q : Matrix ι ι R}
    (hQ : IsOrthogonalMatrix Q) :
    IsOrthogonalMatrix Qᵀ := by
  have hmem : Q ∈ Matrix.orthogonalGroup ι R :=
    (Matrix.mem_orthogonalGroup_iff' (A := Q)).2 hQ
  have hqqt : Q * Qᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := Q)).1 hmem
  simpa [IsOrthogonalMatrix] using hqqt

end CommRingPresentation

section Transport

variable {ι : Type*}
variable {R : Type*}

section TransportCommSemiring

variable [CommSemiring R]

/-- Transport a QR decomposition back across an orthogonal left factor,
assuming both the left factor and its transpose are orthogonal. -/
theorem qr_transport_of_orthogonal_left_of_transpose
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (H A : Matrix ι ι R)
    (hH : IsOrthogonalMatrix H)
    (hHT : IsOrthogonalMatrix Hᵀ)
    (hQR : HasQR (H * A)) :
    HasQR A := by
  rcases hQR with ⟨⟨Q, R'⟩, hprop, hEq⟩
  refine ⟨(Hᵀ * Q, R'), ?_, ?_⟩
  · constructor
    · exact isOrthogonalMatrix_mul hHT hprop.1
    · exact hprop.2
  · calc
      A = (Hᵀ * H) * A := by
        have hHH := congrArg (fun M => M * A) hH
        simpa [IsOrthogonalMatrix, Matrix.mul_assoc] using hHH.symm
      _ = Hᵀ * (H * A) := by rw [Matrix.mul_assoc]
      _ = Hᵀ * (Q * R') := by rw [hEq]
      _ = (Hᵀ * Q) * R' := by rw [Matrix.mul_assoc]

end TransportCommSemiring

section TransportCommRing

variable [CommRing R]

/-- Transport a QR decomposition back across an orthogonal left factor. -/
theorem qr_transport_of_orthogonal_left
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (H A : Matrix ι ι R)
    (hH : IsOrthogonalMatrix H)
    (hQR : HasQR (H * A)) :
    HasQR A :=
  qr_transport_of_orthogonal_left_of_transpose H A hH (isOrthogonalMatrix_transpose hH) hQR

end TransportCommRing

end Transport

end MatDecompFormal.Instances
