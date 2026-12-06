/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.Householder
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Driver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# QR Factorization by Householder Reflections

This module develops real QR factorizations whose orthogonal factor is a
product of Householder matrices.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Framework
open MatDecompFormal.Components.Properties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The leading-column Householder transformation for ordinary real QR reduction. -/
noncomputable abbrev qrHouseholderTransform
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :=
  qrDirectOrthogonalTransform ι

/-- The square-matrix induction driver for ordinary real QR using Householder reduction. -/
noncomputable abbrev qr_householder_framework_inst := qr_framework_inst

/-- A matrix is a Householder product if it is the ordered product of a finite
list of Householder matrices. -/
def IsHouseholderProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Prop :=
  IsProductOf IsHouseholderMatrix Q

/-- A QR factorization whose orthogonal factor is a finite ordered product of Householder matrices. -/
abbrev HasHouseholderQR [LinearOrder ι] (A : Matrix ι ι ℝ) : Prop :=
  HasStructuredQR IsHouseholderProduct A

/-- The existence of a QR factorization with a Householder product as its orthogonal factor. -/
abbrev HasHouseholderProductQR [LinearOrder ι] (A : Matrix ι ι ℝ) : Prop :=
  HasHouseholderQR A

/-- A QR factorization together with an ordered list of Householder matrices whose
product is its orthogonal factor. -/
abbrev HouseholderQRTrace [LinearOrder ι] (A : Matrix ι ι ℝ) : Prop :=
  QRProductTrace IsHouseholderMatrix A

/-- A Householder QR factorization is a QR factorization with the same factors. -/
lemma hasQR_of_hasHouseholderQR
    [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : HasHouseholderQR A) :
    HasQR A := by
  exact hasQR_of_hasStructuredQR hA

/-- A Householder QR factorization gives a trace by recording the list for its orthogonal factor. -/
lemma householderQRTrace_of_hasHouseholderQR
    [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : HasHouseholderQR A) :
    HouseholderQRTrace A := by
  exact qrProductTrace_of_hasStructuredQR hA

/-- A Householder QR trace gives a Householder QR factorization using its recorded list. -/
lemma hasHouseholderQR_of_householderQRTrace
    [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : HouseholderQRTrace A) :
    HasHouseholderQR A := by
  exact hasStructuredQR_of_qrProductTrace hA

/-- The factors in a Householder QR trace give a QR factorization. -/
lemma hasQR_of_householderQRTrace
    [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : HouseholderQRTrace A) :
    HasQR A := by
  exact hasQR_of_qrProductTrace hA

/-- When the leading column of `A` still needs reduction, the orthogonal step is
a Householder matrix with normal given by the head axis minus the normalized head column. -/
lemma qrHeadOrthogonalStep_isHouseholderMatrix
    [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ¬ QRReady ι A) :
    IsHouseholderMatrix (qrHeadOrthogonalStep ι A hA) := by
  refine ⟨qrHeadAxisVec ι - qrHeadUnitVec ι A hA, ?_⟩
  simp [householderMatrix, qrHeadOrthogonalStep, qrHeadBasis,
    qrHeadReflector, qrHeadAxisVec]

/-- The orthogonal step for a matrix that is not QR-ready is a one-factor Householder product. -/
lemma qrHeadOrthogonalStep_isHouseholderProduct
    [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ¬ QRReady ι A) :
    IsHouseholderProduct (qrHeadOrthogonalStep ι A hA) := by
  refine ⟨[qrHeadOrthogonalStep ι A hA], ?_, ?_⟩
  · intro M hM
    simp at hM
    rcases hM with rfl
    exact qrHeadOrthogonalStep_isHouseholderMatrix A hA
  · simp [matrixProduct]

/-- The transpose of a Householder product is a Householder product, obtained by reversing
the list of transposed factors. -/
lemma isHouseholderProduct_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : IsHouseholderProduct Q) :
    IsHouseholderProduct Qᵀ := by
  exact isProductOf_transpose
    IsHouseholderMatrix
    (h_mem := fun M hM => isHouseholderMatrix_transpose hM)
    hQ

/-- If `H` and `Hᵀ` are orthogonal and `Hᵀ` is a Householder product, then a
Householder QR factorization of `H * A` gives one of `A` by multiplying its
orthogonal factor by `Hᵀ` on the left. -/
theorem householder_transport_of_orthogonal_left_of_transpose
    [LinearOrder ι]
    (H A : Matrix ι ι ℝ)
    (hH_prod_T : IsHouseholderProduct Hᵀ)
    (hH_orth : IsOrthogonalMatrix H)
    (hH_orth_T : IsOrthogonalMatrix Hᵀ)
    (hQR : HasHouseholderQR (H * A)) :
    HasHouseholderQR A := by
  rcases hQR with ⟨Q, R', hQ_prod, hQ_orth, hR, hEq⟩
  refine ⟨Hᵀ * Q, R', ?_, ?_, hR, ?_⟩
  · exact isProductOf_mul
      IsHouseholderMatrix
      hH_prod_T
      hQ_prod
  · exact isOrthogonalMatrix_mul hH_orth_T hQ_orth
  · calc
      A = (Hᵀ * H) * A := by
        have hHH := congrArg (fun M => M * A) hH_orth
        simpa [IsOrthogonalMatrix, Matrix.mul_assoc] using hHH.symm
      _ = Hᵀ * (H * A) := by rw [Matrix.mul_assoc]
      _ = Hᵀ * (Q * R') := by rw [hEq]
      _ = (Hᵀ * Q) * R' := by rw [Matrix.mul_assoc]

/-- If `H` is an orthogonal Householder product, then a Householder QR
factorization of `H * A` gives one of `A`. -/
theorem householder_transport_of_orthogonal_left
    [LinearOrder ι]
    (H A : Matrix ι ι ℝ)
    (hH_prod : IsHouseholderProduct H)
    (hH_orth : IsOrthogonalMatrix H)
    (hQR : HasHouseholderQR (H * A)) :
    HasHouseholderQR A := by
  exact householder_transport_of_orthogonal_left_of_transpose H A
    (isHouseholderProduct_transpose hH_prod)
    hH_orth
    (isOrthogonalMatrix_transpose hH_orth)
    hQR

/-- Every orthogonal real matrix is a finite ordered product of Householder matrices. -/
lemma isHouseholderProduct_of_isOrthogonalMatrix
    (Q : Matrix ι ι ℝ)
    (hQ : IsOrthogonalMatrix Q) :
    IsHouseholderProduct Q := by
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin Q
  have hcomp : L.adjoint.comp L = 1 := by
    ext x i
    have hAdj : L.adjoint = Matrix.toEuclideanLin Qᵀ := by
      symm
      simpa [L] using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := Q))
    have hQvec : (Qᵀ * Q) *ᵥ x.ofLp = x.ofLp := by
      simpa [IsOrthogonalMatrix] using congrArg (fun M => M *ᵥ x.ofLp) hQ
    calc
      ((L.adjoint.comp L) x) i = (((Qᵀ * Q) *ᵥ x.ofLp) i) := by
        simp [LinearMap.comp_apply, hAdj, L, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = x.ofLp i := by simpa using congrArg (fun v => v i) hQvec
      _ = x i := by rfl
  have hinner : ∀ x y : EuclideanSpace ℝ ι, inner ℝ (L x) (L y) = inner ℝ x y := by
    intro x y
    calc
      inner ℝ (L x) (L y) = inner ℝ x (L.adjoint (L y)) := by
        simpa using (LinearMap.adjoint_inner_right L x (L y)).symm
      _ = inner ℝ x ((L.adjoint.comp L) y) := by rfl
      _ = inner ℝ x y := by
            rw [hcomp]
            rfl
  let li : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι := L.isometryOfInner hinner
  let φ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := li.toLinearIsometryEquiv rfl
  have hφL : φ.toLinearMap = L := by
    ext x
    rfl
  have hφQ : householderStdMatrix ι φ = Q := by
    calc
      householderStdMatrix ι φ =
          LinearMap.toMatrix
            (EuclideanSpace.basisFun ι ℝ).toBasis
            (EuclideanSpace.basisFun ι ℝ).toBasis
            L := by
              simp [householderStdMatrix, hφL]
      _ = Q := by
            simp [L, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rcases LinearIsometryEquiv.reflections_generate_dim φ with ⟨l, _, hfac⟩
  refine ⟨l.map (fun u => householderMatrix ι u), ?_, ?_⟩
  · intro M hM
    rcases List.mem_map.mp hM with ⟨u, -, rfl⟩
    exact ⟨u, rfl⟩
  · rw [← hφQ, hfac, householderStdMatrix_prod]
    simp [List.map_map, Function.comp_def, matrixProduct_eq_prod]

/-- The transpose of a Householder matrix is a left inverse. -/
lemma isHouseholderMatrix_isOrthogonal
    {Q : Matrix ι ι ℝ}
    (hQ : IsHouseholderMatrix Q) :
    IsOrthogonalMatrix Q := by
  rcases hQ with ⟨u, rfl⟩
  exact (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 (householderMatrix_mem_orthogonalGroup ι u)

/-- Reindexing rows and columns by the same equivalence preserves the Householder product property. -/
lemma isHouseholderProduct_reindex
    {α β : Type*}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β)
    {Q : Matrix α α ℝ}
    (hQ : IsHouseholderProduct Q) :
    IsHouseholderProduct (Matrix.reindex e e Q) := by
  exact isProductOf_map_to_product
    (fun M : Matrix α α ℝ => IsHouseholderMatrix M)
    (fun M : Matrix β β ℝ => IsHouseholderMatrix M)
    (f := fun M => Matrix.reindex e e M)
    (by simp)
    (by
      intro A B
      simp [Matrix.submatrix_mul_equiv])
    (by
      intro M hM
      exact isHouseholderProduct_of_isOrthogonalMatrix
        (Matrix.reindex e e M)
        ((isOrthogonalMatrix_reindex (e := e) (Q := M)).1
          (isHouseholderMatrix_isOrthogonal hM)))
    hQ

/-- Adjoining a leading singleton identity block to a Householder product gives
a Householder product on the extended index type. -/
lemma isHouseholderProduct_blockDiag_one
    {β : Type*} [Fintype β] [DecidableEq β]
    {Q : Matrix β β ℝ}
    (hQ : IsHouseholderProduct Q) :
    IsHouseholderProduct
      (fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 Q : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) ℝ) := by
  exact isProductOf_map_to_product
    (fun M : Matrix β β ℝ => IsHouseholderMatrix M)
    (fun M : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) ℝ => IsHouseholderMatrix M)
    (f := fun M => fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 M)
    Matrix.fromBlocks_one
    (by
      intro A B
      have hPlain : fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (A * B) =
          fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 A *
            fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 B := by
        simp [Matrix.fromBlocks_multiply]
      exact hPlain)
    (by
      intro M hM
      exact isHouseholderProduct_of_isOrthogonalMatrix
        (fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 M)
        (isOrthogonalMatrix_blockDiag_one (isHouseholderMatrix_isOrthogonal hM)))
    hQ

/-- On a subsingleton index type, `A` has a Householder QR factorization with
identity orthogonal factor and triangular factor `A`. -/
theorem base_householderQR_subsingleton
    [LinearOrder ι] [Subsingleton ι] (A : Matrix ι ι ℝ) :
    HasHouseholderQR A := by
  refine ⟨1, A, ?_, ?_, ?_, ?_⟩
  · exact isProductOf_one IsHouseholderMatrix
  · exact isOrthogonalMatrix_one
  · exact isUpperTriangular_of_subsingleton A
  · simp

/-- The predicate that a matrix in the real square-matrix universe admits a Householder QR factorization. -/
def HouseholderQR_P (x : SquareUniverse ℝ) : Prop :=
  HasHouseholderQR x.A

/-- The QR-ready transformation by left multiplication with a Householder product,
carrying orthogonality and product certificates for both the matrix and its transpose. -/
noncomputable def qrHouseholderTransformStrong
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    MatDecompFormal.Abstractions.Transformation (Matrix ι ι ℝ) where
  T := { Q : Matrix ι ι ℝ //
    IsOrthogonalMatrix Q ∧ IsHouseholderProduct Q ∧
      IsHouseholderProduct Qᵀ ∧ IsOrthogonalMatrix Qᵀ }
  Goal := QRReady ι
  decGoal := by infer_instance
  apply := fun Q A => Q.1 * A
  find := fun A hA =>
    ⟨qrHeadOrthogonalStep ι A hA,
      ⟨qrHeadOrthogonalStep_isOrthogonal ι A hA,
        (show IsHouseholderProduct (qrHeadOrthogonalStep ι A hA) from
          qrHeadOrthogonalStep_isHouseholderProduct A hA),
        isHouseholderProduct_transpose
          (show IsHouseholderProduct (qrHeadOrthogonalStep ι A hA) from
            qrHeadOrthogonalStep_isHouseholderProduct A hA),
        isOrthogonalMatrix_transpose (qrHeadOrthogonalStep_isOrthogonal ι A hA)⟩⟩
  find_spec := by
    intro A hA
    simpa using qrHeadOrthogonalStep_spec ι A hA

/-- Householder QR reduction on the leading column followed by descent to the trailing
submatrix, with index cardinality as the decreasing measure. -/
noncomputable def qrHouseholderStrategyCoreStrong : SquareStrategyCore ℝ where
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
      { transform := qrHouseholderTransformStrong ι
        reduction := qrHeadTailSubmatrixReduction ι
        goal_is_sliceable := by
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

/-- If `A` is QR-ready and its trailing principal submatrix has a Householder QR
factorization, then `A` has a Householder QR factorization. -/
theorem householderQRReady_headTailSubmatrixLift
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℝ)
    (hA : QRReady ι A)
    (hP :
      HasHouseholderQR
        (A.submatrix
          (fun i : QRTailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr i))
          (fun j : QRTailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr j)))) :
    HasHouseholderQR A := by
  classical
  let e : ι ≃ Unit ⊕ₗ QRTailIdx ι := headTailLexEquiv (α := ι)
  let Ablk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) ℝ :=
    Matrix.reindex e e A
  have hSlice :
      A.submatrix
          (fun i : QRTailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr i))
          (fun j : QRTailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr j)) =
        Ablk.toBlocks₂₂ := by
    simpa [Ablk, e] using qr_headTailSlice_eq_tailBlock A
  have hA21 : Ablk.toBlocks₂₁ = 0 := by
    exact hA
  rcases (show HasHouseholderQR Ablk.toBlocks₂₂ by rwa [hSlice] at hP) with
    ⟨Q', R', hQprod', hQorth', hR', hEq'⟩
  let Qblk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) ℝ :=
    fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 Q'
  let Rblk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) ℝ :=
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
  refine
    ⟨Matrix.reindex e.symm e.symm Qblk,
      Matrix.reindex e.symm e.symm Rblk, ?_, ?_, ?_, hEqA⟩
  · exact isHouseholderProduct_reindex (e := e.symm)
      (isHouseholderProduct_blockDiag_one hQprod')
  · exact
      (isOrthogonalMatrix_reindex (e := e.symm) (Q := Qblk)).1
        (isOrthogonalMatrix_blockDiag_one hQorth')
  · have hRblk : IsUpperTriangular Rblk := by
      rw [show Rblk = (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 R' :
        Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) ℝ) by rfl]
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

/-- If `x` has no positive-dimensional representative or satisfies the base measure bound,
its matrix has a Householder QR factorization. -/
theorem householderQR_base_univ (x : SquareUniverse ℝ) :
    ((∀ (x_sub : PosSquareUniverse ℝ), (x_sub : SquareUniverse ℝ) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      HouseholderQR_P x := by
  intro hx
  have h_zero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  have hsub : Subsingleton x.ι :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp [h_zero])
  exact @base_householderQR_subsingleton x.ι _ _ _ hsub x.A

/-- The transport and trailing-submatrix lifting laws for the Householder QR strategy. -/
noncomputable def qr_householder_strategy_proof_strong :
    SquareStrategyProofData ℝ HouseholderQR_P qrHouseholderStrategyCoreStrong where
  transport := by
    intro ι fι dι oι nι A B hBA hP
    rcases hBA with rfl | ⟨t, rfl⟩
    · exact hP
    · rcases t with ⟨H, hH⟩
      exact householder_transport_of_orthogonal_left_of_transpose H A
        hH.2.2.1 hH.1 hH.2.2.2 hP
  lift := by
    intro ι fι dι oι nι A hA hP
    exact householderQRReady_headTailSubmatrixLift A hA hP

/-- The Householder QR strategy equipped with its transport and lifting laws. -/
noncomputable def qr_householder_strategy_data_strong : SquareStrategyData ℝ HouseholderQR_P :=
  mkSquareStrategyData
    qrHouseholderStrategyCoreStrong
    qr_householder_strategy_proof_strong

/-- The square-matrix induction driver for Householder-product QR, using the base
factorization and the leading-column and trailing-submatrix strategy. -/
noncomputable def qr_householder_framework_inst_strong : SquareSubtypeInductionInstance ℝ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    HouseholderQR_P
    householderQR_base_univ
    qr_householder_strategy_data_strong

/-- Every real square matrix on a finite ordered index type has a QR factorization
with a Householder product as its orthogonal factor. The factorization follows
by induction using the leading-column reduction and the trailing principal submatrix. -/
theorem exists_qr_decomposition_householder [LinearOrder ι] (A : Matrix ι ι ℝ) :
    HasHouseholderQR A := by
  by_cases h_sub : Subsingleton ι
  · exact base_householderQR_subsingleton A
  · exact SquareSubtypeInductionInstance.prove_for_matrix qr_householder_framework_inst_strong A

/-- Every real square matrix on a finite ordered index type has a QR factorization
whose orthogonal factor is a Householder product. -/
theorem exists_householder_product_qr [LinearOrder ι] (A : Matrix ι ι ℝ) :
    HasHouseholderProductQR A :=
  exists_qr_decomposition_householder A

/-- Every real square matrix on a finite ordered index type has a QR factorization
with an ordered list of Householder matrices whose product is the final orthogonal factor.
The trace specifies the product and the final QR equations. -/
theorem exists_householder_qr_with_product_trace [LinearOrder ι] (A : Matrix ι ι ℝ) :
    HouseholderQRTrace A :=
  householderQRTrace_of_hasHouseholderQR
    (exists_qr_decomposition_householder A)

/-- Every real square matrix on a finite ordered index type admits a Householder QR
trace recording a product for its final orthogonal factor. -/
theorem exists_householder_qr_with_trace [LinearOrder ι] (A : Matrix ι ι ℝ) :
    HouseholderQRTrace A :=
  exists_householder_qr_with_product_trace A

/-- Every real square matrix on a finite ordered index type has a QR factorization,
obtained by forgetting the product structure of the orthogonal factor. -/
theorem exists_qr_decomposition_householder_hasQR [LinearOrder ι] (A : Matrix ι ι ℝ) : HasQR A :=
  hasQR_of_hasHouseholderQR (exists_qr_decomposition_householder A)

end MatDecompFormal.Instances
