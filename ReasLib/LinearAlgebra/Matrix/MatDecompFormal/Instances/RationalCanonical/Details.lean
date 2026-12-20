/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecompositionSquareSubtype
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Hessenberg.Details
import ReasLib.LinearAlgebra.Matrix.Companion

/-!
# Rational Canonical Form Details

Rational-canonical block data decomposes a square matrix into companion blocks
with monic polynomials of positive degree. The similarity predicate uses explicit
two-sided inverses and is closed under reindexing and lexicographic block sums.
-/

universe u v w u' v'

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework
open scoped Polynomial

variable {K : Type w} {ι : Type u}

/--
Data exhibiting a matrix as a block diagonal of companion matrices of monic
polynomials. Each block has positive size equal to its polynomial degree.
The finite block enumeration and decidable equality are explicit, and
`blockIndexEquiv` identifies the ambient index with the dependent family
of block coordinates.
-/
structure RationalCanonicalMatrixData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (C : Matrix ι ι K) where
  block : Type u
  fintype_block : Fintype block
  decEq_block : DecidableEq block
  invariantFactor : block → K[X]
  invariantFactor_monic : ∀ b, (invariantFactor b).Monic
  blockSize : block → Nat
  blockSize_pos : ∀ b, 0 < blockSize b
  blockSize_eq_natDegree : ∀ b, blockSize b = (invariantFactor b).natDegree
  total_size : (∑ b ∈ @Finset.univ block fintype_block, blockSize b) = Fintype.card ι
  blockIndexEquiv : ι ≃ (b : block) × Fin (blockSize b)
  block_form :
    Matrix.reindex blockIndexEquiv blockIndexEquiv C =
      @Matrix.blockDiagonal' block _ _ K decEq_block _ fun b =>
        Matrix.reindex
          (finCongr (blockSize_eq_natDegree b).symm)
          (finCongr (blockSize_eq_natDegree b).symm)
          (companionMatrixFin (invariantFactor b))

/-- The matrix admits a block decomposition into companion matrices of monic
positive-degree polynomials. -/
def IsRationalCanonicalMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (C : Matrix ι ι K) : Prop :=
  Nonempty (RationalCanonicalMatrixData C)

/--
A single companion block gives a rational-canonical decomposition with one
block indexed by its polynomial degree.
-/
theorem isRationalCanonicalMatrix_singleCompanion
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (C : Matrix ι ι K) (p : K[X])
    (h : SingleCompanionBlockForm C p) :
    IsRationalCanonicalMatrix C := by
  refine ⟨{
    block := PUnit
    fintype_block := inferInstance
    decEq_block := inferInstance
    invariantFactor := fun _ => p
    invariantFactor_monic := fun _ => h.1
    blockSize := fun _ => p.natDegree
    blockSize_pos := fun _ => ?_
    blockSize_eq_natDegree := fun _ => ?_
    total_size := ?_
    blockIndexEquiv := ?_
    block_form := ?_
  }⟩
  · exact h.2.1
  · rfl
  · simpa using h.2.2.1
  · let e := Classical.choose h.2.2.2
    exact
      { toFun := fun i => ⟨PUnit.unit, e i⟩
        invFun := fun x => e.symm x.2
        left_inv := by
          intro i
          simp
        right_inv := by
          intro x
          cases x.1
          simp }
  · let e := Classical.choose h.2.2.2
    have he := Classical.choose_spec h.2.2.2
    ext x y
    cases x with
    | mk bx ix =>
      cases y with
      | mk bY iy =>
        cases bx
        cases bY
        have hentry := congrFun (congrFun he ix) iy
        simpa [Matrix.reindex_apply, Matrix.blockDiagonal'] using hentry

/-- The companion matrix of a monic positive-degree polynomial has rational-canonical block form. -/
theorem isRationalCanonicalMatrix_companionMatrixFin
    [Field K] (p : K[X]) (hmonic : p.Monic) (hpos : 0 < p.natDegree) :
    IsRationalCanonicalMatrix (companionMatrixFin p) :=
  isRationalCanonicalMatrix_singleCompanion
    (companionMatrixFin p) p
    (singleCompanionBlockForm_companionMatrixFin p hmonic hpos)

/-- Every one-dimensional block is rational-canonical. -/
theorem isRationalCanonicalMatrix_unit
    [Field K] (C : Matrix Unit Unit K) :
    IsRationalCanonicalMatrix C :=
  isRationalCanonicalMatrix_singleCompanion C
    (Polynomial.X - Polynomial.C (C () ()))
    (singleCompanionBlockForm_unit_X_sub_C C)

/-- Reindex the ambient matrix while retaining the same companion blocks and their coordinates. -/
def RationalCanonicalMatrixData.reindex
    [Field K]
    {ι κ : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    {C : Matrix ι ι K} (d : RationalCanonicalMatrixData C) (e : ι ≃ κ) :
    RationalCanonicalMatrixData (Matrix.reindex e e C) := by
  refine {
    block := d.block
    fintype_block := d.fintype_block
    decEq_block := d.decEq_block
    invariantFactor := d.invariantFactor
    invariantFactor_monic := d.invariantFactor_monic
    blockSize := d.blockSize
    blockSize_pos := d.blockSize_pos
    blockSize_eq_natDegree := d.blockSize_eq_natDegree
    total_size := ?_
    blockIndexEquiv := e.symm.trans d.blockIndexEquiv
    block_form := ?_
  }
  · simpa [Fintype.card_congr e] using d.total_size
  · ext x y
    simpa [Matrix.reindex_apply] using congrFun (congrFun d.block_form x) y

/-- Rational-canonical block form is preserved by simultaneous row and column reindexing. -/
theorem isRationalCanonicalMatrix_reindex
    [Field K]
    {ι κ : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {C : Matrix ι ι K}
    (hC : IsRationalCanonicalMatrix C) :
    IsRationalCanonicalMatrix (Matrix.reindex e e C) := by
  rcases hC with ⟨d⟩
  exact ⟨d.reindex e⟩

/-- The block diagonal of two matrices with zero off-diagonal blocks, indexed by the
lexicographic sum of the original indices. -/
noncomputable def rationalCanonicalBlockDiagLex
    [Zero K] {α : Type u} {β : Type v}
    (A : Matrix α α K) (B : Matrix β β K) :
    Matrix (α ⊕ₗ β) (α ⊕ₗ β) K :=
  Matrix.reindex (sumToLexEquiv α β) (sumToLexEquiv α β)
    (Matrix.fromBlocks A 0 0 B : Matrix (α ⊕ β) (α ⊕ β) K)

/-- Reindexing both blocks reindexes the lexicographic block diagonal matrix. -/
theorem rationalCanonicalBlockDiagLex_reindex
    [Zero K]
    {α : Type u} {α' : Type u'} {β : Type v} {β' : Type v'}
    (eα : α ≃ α') (eβ : β ≃ β')
    (A : Matrix α α K) (B : Matrix β β K) :
    Matrix.reindex
        ((sumToLexEquiv α β).symm.trans
          ((Equiv.sumCongr eα eβ).trans
            (sumToLexEquiv α' β')))
        ((sumToLexEquiv α β).symm.trans
          ((Equiv.sumCongr eα eβ).trans
            (sumToLexEquiv α' β')))
        (rationalCanonicalBlockDiagLex A B) =
      rationalCanonicalBlockDiagLex
        (Matrix.reindex eα eα A)
        (Matrix.reindex eβ eβ B) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [rationalCanonicalBlockDiagLex, sumToLexEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_def] <;> rfl

private theorem sum_blockSizes_lifted
    {b₁ : Type u} {b₂ : Type v} [Fintype b₁] [Fintype b₂]
    (size₁ : b₁ → Nat) (size₂ : b₂ → Nat) :
    (∑ b : ULift.{max u v, u} b₁ ⊕ ULift.{max u v, v} b₂,
      Sum.elim (fun b => size₁ b.down) (fun b => size₂ b.down) b) =
      (∑ b, size₁ b) + (∑ b, size₂ b) := by
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl))
    (Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl))

/-- The lexicographic block diagonal of two rational-canonical matrices has
rational-canonical block form indexed by the lifted disjoint union of their
companion-block families. -/
theorem isRationalCanonicalMatrix_blockDiag_lex
    [Field K]
    {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [LinearOrder α] [LinearOrder β]
    (C₁ : Matrix α α K) (C₂ : Matrix β β K)
    (h₁ : IsRationalCanonicalMatrix C₁) (h₂ : IsRationalCanonicalMatrix C₂) :
    IsRationalCanonicalMatrix (rationalCanonicalBlockDiagLex C₁ C₂) := by
  classical
  rcases h₁ with ⟨d₁⟩
  rcases h₂ with ⟨d₂⟩
  refine ⟨{
    block := ULift.{max u v, u} d₁.block ⊕ ULift.{max u v, v} d₂.block
    fintype_block := @instFintypeSum _ _
      (@ULift.fintype _ d₁.fintype_block) (@ULift.fintype _ d₂.fintype_block)
    decEq_block := inferInstance
    invariantFactor := fun b => match b with
      | Sum.inl b => d₁.invariantFactor b.down
      | Sum.inr b => d₂.invariantFactor b.down
    invariantFactor_monic := ?_
    blockSize := Sum.elim (fun b => d₁.blockSize b.down) (fun b => d₂.blockSize b.down)
    blockSize_pos := ?_
    blockSize_eq_natDegree := ?_
    total_size := ?_
    blockIndexEquiv := ?_
    block_form := ?_
  }⟩
  · intro b
    cases b with
    | inl b => exact d₁.invariantFactor_monic b.down
    | inr b => exact d₂.invariantFactor_monic b.down
  · intro b
    cases b with
    | inl b => exact d₁.blockSize_pos b.down
    | inr b => exact d₂.blockSize_pos b.down
  · intro b
    cases b with
    | inl b => exact d₁.blockSize_eq_natDegree b.down
    | inr b => exact d₂.blockSize_eq_natDegree b.down
  · have hsum := @sum_blockSizes_lifted _ _ d₁.fintype_block d₂.fintype_block
      d₁.blockSize d₂.blockSize
    rw [d₁.total_size, d₂.total_size] at hsum
    simpa only [Fintype.card_lex, Fintype.card_sum] using hsum
  · exact
      (sumToLexEquiv α β).symm.trans <|
        (Equiv.sumCongr d₁.blockIndexEquiv d₂.blockIndexEquiv).trans <|
        (Equiv.sumCongr
          (Equiv.sigmaCongr Equiv.ulift.symm
            (fun b => Equiv.cast (by simp)))
          (Equiv.sigmaCongr Equiv.ulift.symm
            (fun b => Equiv.cast (by simp)))).trans <|
          (Equiv.sumSigmaDistrib
            (fun b : ULift.{max u v, u} d₁.block ⊕
                ULift.{max u v, v} d₂.block =>
              Fin (Sum.elim (fun b => d₁.blockSize b.down)
                (fun b => d₂.blockSize b.down) b))).symm
  · ext x y
    rcases x with ⟨bx, ix⟩
    rcases y with ⟨bY, iy⟩
    cases bx with
    | inl bx =>
      cases bY with
      | inl bRight =>
        have hentry := congrFun (congrFun d₁.block_form ⟨bx.down, ix⟩) ⟨bRight.down, iy⟩
        simpa [rationalCanonicalBlockDiagLex, Matrix.reindex_apply,
          Matrix.blockDiagonal'] using! hentry
      | inr bRight =>
        change (0 : K) = _
        simp [Matrix.blockDiagonal']
    | inr bx =>
      cases bY with
      | inl bRight =>
        change (0 : K) = _
        simp [Matrix.blockDiagonal']
      | inr bRight =>
        have hentry := congrFun (congrFun d₂.block_form ⟨bx.down, ix⟩) ⟨bRight.down, iy⟩
        simpa [rationalCanonicalBlockDiagLex, Matrix.reindex_apply,
          Matrix.blockDiagonal'] using! hentry

/-- The matrix `A` is `P * C * Pinv` for a matrix `C` in rational-canonical
block form and two-sided inverses `P` and `Pinv`. -/
def HasRationalCanonical
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  ∃ P : Matrix ι ι K, ∃ Pinv : Matrix ι ι K, ∃ C : Matrix ι ι K,
    HasMatrixInverse P Pinv ∧
    IsRationalCanonicalMatrix C ∧
    A = P * C * Pinv

/-- A rational-canonical matrix is trivially similar to itself. -/
theorem hasRationalCanonical_of_isRationalCanonicalMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} (hA : IsRationalCanonicalMatrix A) :
    HasRationalCanonical A := by
  refine ⟨1, 1, A, ?_, hA, ?_⟩
  · constructor <;> simp
  · simp

/-- Every one-dimensional block has a rational-canonical similarity witness. -/
theorem hasRationalCanonical_unit
    [Field K] (C : Matrix Unit Unit K) :
    HasRationalCanonical C :=
  hasRationalCanonical_of_isRationalCanonicalMatrix
    (isRationalCanonicalMatrix_unit C)

/-- Rational-canonical similarity witnesses are invariant under reindexing. -/
theorem hasRationalCanonical_reindex
    [Field K]
    {ι κ : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {A : Matrix ι ι K}
    (hA : HasRationalCanonical A) :
    HasRationalCanonical (Matrix.reindex e e A) := by
  rcases hA with ⟨P, Pinv, C, hInv, hC, hEq⟩
  refine ⟨Matrix.reindex e e P, Matrix.reindex e e Pinv,
    Matrix.reindex e e C, ?_, ?_, ?_⟩
  · constructor
    · simpa [Matrix.submatrix_mul_equiv] using congrArg (Matrix.reindex e e) hInv.1
    · simpa [Matrix.submatrix_mul_equiv] using congrArg (Matrix.reindex e e) hInv.2
  · exact isRationalCanonicalMatrix_reindex e hC
  · simpa [Matrix.submatrix_mul_equiv] using congrArg (Matrix.reindex e e) hEq

/-- Block-diagonal matrix inverses combine over the lexicographic sum index. -/
theorem hasMatrixInverse_blockDiag_lex
    [Field K]
    {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P₁ Pinv₁ : Matrix α α K} {P₂ Pinv₂ : Matrix β β K}
    (h₁ : HasMatrixInverse P₁ Pinv₁) (h₂ : HasMatrixInverse P₂ Pinv₂) :
    HasMatrixInverse
      (rationalCanonicalBlockDiagLex P₁ P₂)
      (rationalCanonicalBlockDiagLex Pinv₁ Pinv₂) := by
  constructor
  · simp [rationalCanonicalBlockDiagLex, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, h₁.1, h₂.1]
  · simp [rationalCanonicalBlockDiagLex, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, h₁.2, h₂.2]

/--
If each matrix is similar to a rational-canonical block form, their
lexicographic block diagonal is similar to the block diagonal of those forms.
-/
theorem hasRationalCanonical_blockDiag_lex
    [Field K]
    {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [LinearOrder α] [LinearOrder β]
    (A₁ : Matrix α α K) (A₂ : Matrix β β K)
    (h₁ : HasRationalCanonical A₁) (h₂ : HasRationalCanonical A₂) :
    HasRationalCanonical (rationalCanonicalBlockDiagLex A₁ A₂) := by
  rcases h₁ with ⟨P₁, Pinv₁, C₁, hInv₁, hC₁, hEq₁⟩
  rcases h₂ with ⟨P₂, Pinv₂, C₂, hInv₂, hC₂, hEq₂⟩
  let P := rationalCanonicalBlockDiagLex P₁ P₂
  let Pinv := rationalCanonicalBlockDiagLex Pinv₁ Pinv₂
  let C := rationalCanonicalBlockDiagLex C₁ C₂
  refine ⟨P, Pinv, C, ?_, ?_, ?_⟩
  · exact hasMatrixInverse_blockDiag_lex hInv₁ hInv₂
  · exact isRationalCanonicalMatrix_blockDiag_lex C₁ C₂ hC₁ hC₂
  · simp [P, Pinv, C, rationalCanonicalBlockDiagLex, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, hEq₁, hEq₂, Matrix.mul_assoc]

/--
The companion matrix of a monic positive-degree polynomial has a
rational-canonical similarity witness with identity change-of-basis matrices.
-/
theorem hasRationalCanonical_companionMatrixFin
    [Field K] (p : K[X]) (hmonic : p.Monic) (hpos : 0 < p.natDegree) :
    HasRationalCanonical (companionMatrixFin p) := by
  refine ⟨1, 1, companionMatrixFin p, ?_, ?_, ?_⟩
  · constructor <;> simp
  · exact isRationalCanonicalMatrix_companionMatrixFin p hmonic hpos
  · simp

/-- The matrix of a square-universe element is similar to rational-canonical block form. -/
def RationalCanonical_P [Field K] (x : SquareUniverse K) : Prop :=
  HasRationalCanonical x.A

/-- Rational-canonical similarity for the matrix of a positive-size square-universe element. -/
def RationalCanonical_P_sub [Field K] (x_sub : PosSquareUniverse K) : Prop :=
  RationalCanonical_P (x_sub : SquareUniverse K)

/-- The positive-size predicate agrees with the square-universe predicate after coercion. -/
@[simp] theorem rationalCanonical_P_compat [Field K] (x_sub : PosSquareUniverse K) :
    RationalCanonical_P_sub x_sub ↔
      RationalCanonical_P (x_sub : SquareUniverse K) :=
  Iff.rfl

/-- Empty matrices have empty rational-canonical block data. -/
theorem isRationalCanonicalMatrix_empty
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι] [IsEmpty ι]
    (C : Matrix ι ι K) :
    IsRationalCanonicalMatrix C := by
  refine ⟨{
    block := ULift.{u} Empty
    fintype_block := inferInstance
    decEq_block := inferInstance
    invariantFactor := fun b => Empty.elim b.down
    invariantFactor_monic := fun b => Empty.elim b.down
    blockSize := fun b => Empty.elim b.down
    blockSize_pos := fun b => Empty.elim b.down
    blockSize_eq_natDegree := fun b => Empty.elim b.down
    total_size := ?_
    blockIndexEquiv := ?_
    block_form := ?_
  }⟩
  · simp
  · exact
      { toFun := fun i => False.elim (IsEmpty.false i)
        invFun := fun x => Empty.elim x.1.down
        left_inv := fun i => False.elim (IsEmpty.false i)
        right_inv := fun x => Empty.elim x.1.down }
  · ext x
    exact Empty.elim x.1.down

/-- Empty matrices have a trivial rational-canonical similarity witness. -/
theorem base_rationalCanonical_empty
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι] [IsEmpty ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A := by
  refine ⟨1, 1, A, ?_, ?_, ?_⟩
  · constructor <;> simp
  · exact isRationalCanonicalMatrix_empty A
  · simp

/--
If `B = Pinv * A * P` for two-sided inverses `P` and `Pinv`, a
rational-canonical similarity witness for `B` gives one for `A`.
-/
theorem rationalCanonical_transport_similarity
    {K : Type v} {ι : Type u} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (P Pinv : Matrix ι ι K) (A B : Matrix ι ι K)
    (hInv : HasMatrixInverse P Pinv)
    (hB : B = Pinv * A * P)
    (hRC : HasRationalCanonical B) :
    HasRationalCanonical A := by
  rcases hRC with ⟨S, Sinv, C, hSInv, hC, hEqB⟩
  refine ⟨P * S, Sinv * Pinv, C, ?_, hC, ?_⟩
  · exact hInv.mul hSInv
  · have hA_back : A = P * B * Pinv := by
      calc
        A = (P * Pinv) * A * (P * Pinv) := by
          simp [hInv.2]
        _ = P * (Pinv * A * P) * Pinv := by
          simp [Matrix.mul_assoc]
        _ = P * B * Pinv := by
          rw [← hB]
    calc
      A = P * B * Pinv := hA_back
      _ = P * (S * C * Sinv) * Pinv := by
        rw [hEqB]
      _ = (P * S) * C * (Sinv * Pinv) := by
        simp [Matrix.mul_assoc]

section Compatibility

/--
There exist two-sided inverse similarity matrices and a similar matrix with
an explicit rational-canonical block witness. This existential presentation is
equivalent to `HasRationalCanonical`.
-/
def RationalCanonicalBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  ∃ P : Matrix ι ι K, ∃ Pinv : Matrix ι ι K, ∃ C : Matrix ι ι K,
    HasMatrixInverse P Pinv ∧
    (∃ _data : RationalCanonicalMatrixData C, True) ∧
    A = P * C * Pinv

/--
Rational-canonical block data conjoined with reflexive equality of `tag`.
The conjunction holds exactly when the block-data proposition holds.
-/
def RationalCanonicalBridgeBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) (A : Matrix ι ι K) : Prop :=
  tag = tag ∧ RationalCanonicalBlockData A

/-- Existence of final rational-canonical block data and two-sided inverse similarity matrices. -/
abbrev RationalCanonicalTrace
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  RationalCanonicalBlockData A

/-- Explicit block data supplies a rational-canonical similarity witness. -/
theorem hasRationalCanonical_of_blockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} :
    RationalCanonicalBlockData A → HasRationalCanonical A := by
  intro hA
  rcases hA with ⟨P, Pinv, C, hInv, hData, hEq⟩
  rcases hData with ⟨data, _⟩
  exact ⟨P, Pinv, C, hInv, ⟨data⟩, hEq⟩

/-- A rational-canonical similarity witness supplies the explicit block-data existential. -/
theorem rationalCanonicalBlockData_of_hasRationalCanonical
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} :
    HasRationalCanonical A → RationalCanonicalBlockData A := by
  intro hA
  rcases hA with ⟨P, Pinv, C, hInv, hC, hEq⟩
  rcases hC with ⟨data⟩
  exact ⟨P, Pinv, C, hInv, ⟨data, trivial⟩, hEq⟩

/-- A tagged block-data witness implies the underlying block-data proposition. -/
theorem rationalCanonicalBlockData_of_bridgeBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {tag : String} {A : Matrix ι ι K} :
    RationalCanonicalBridgeBlockData tag A → RationalCanonicalBlockData A := by
  intro hA
  exact hA.2

/-- A block-data witness extends to the tagged proposition for any string. -/
theorem rationalCanonicalBridgeBlockData_of_blockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) {A : Matrix ι ι K} :
    RationalCanonicalBlockData A → RationalCanonicalBridgeBlockData tag A := by
  intro hA
  exact ⟨rfl, hA⟩

/-- Tagged block data supplies a rational-canonical similarity witness. -/
theorem hasRationalCanonical_of_rationalCanonicalBridgeBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {tag : String} {A : Matrix ι ι K} :
    RationalCanonicalBridgeBlockData tag A → HasRationalCanonical A :=
  hasRationalCanonical_of_blockData ∘ rationalCanonicalBlockData_of_bridgeBlockData

end Compatibility

end MatDecompFormal.Instances
