/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecompositionSquareSubtype
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Schur.Direct

/-!
# Jordan Form Details

This file contains the matrix-level target predicate for Jordan form.  The
descent driver and the one-step oracle are defined in later files.
-/

universe u v w

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {K : Type v} {ι : Type u}

/-- Standard finite Jordan block with eigenvalue `lam` and size `n`. -/
def jordanBlock [Zero K] [One K] (lam : K) (n : Nat) :
    Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if i = j then lam
    else if (i : Nat) + 1 = (j : Nat) then 1
    else 0

/--
Data witnessing that a matrix is a block diagonal matrix of Jordan blocks.

The witness records a finite block family with decidable equality, eigenvalues,
positive block sizes, an ambient index equivalence, and the block-matrix
equation after reindexing.
-/
structure JordanMatrixData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (J : Matrix ι ι K) where
  block : Type u
  fintype_block : Fintype block := by infer_instance
  decEq_block : DecidableEq block := by infer_instance
  eigenvalue : block → K
  blockSize : block → Nat
  blockSize_pos : ∀ b, 0 < blockSize b
  total_size : (∑ b ∈ @Finset.univ block fintype_block, blockSize b) = Fintype.card ι
  blockIndexEquiv : ι ≃ (b : block) × Fin (blockSize b)
  block_form :
    Matrix.reindex blockIndexEquiv blockIndexEquiv J =
      @Matrix.blockDiagonal' block _ _ K decEq_block _ fun b =>
        jordanBlock (eigenvalue b) (blockSize b)

/-- The matrix admits a block decomposition into positive-size Jordan blocks. -/
def IsJordanMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (J : Matrix ι ι K) : Prop :=
  Nonempty (JordanMatrixData J)

/-- The matrix is similar via an invertible matrix to a matrix in Jordan form. -/
def HasJordanMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  ∃ P : Matrix ι ι K, ∃ J : Matrix ι ι K,
    InvertibleMatrix P ∧ IsJordanMatrix J ∧ A = P * J * P⁻¹

/--
Explicit block-data witness for ordinary Jordan form.

This exposes the final similarity matrix and an actual `JordanMatrixData`
payload for the Jordan matrix.  It is equivalent to `HasJordanMatrix`, but the
block decomposition is no longer hidden behind the `IsJordanMatrix` wrapper.
-/
def JordanBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  ∃ P : Matrix ι ι K, ∃ J : Matrix ι ι K,
    InvertibleMatrix P ∧
    (∃ _data : JordanMatrixData J, True) ∧
    A = P * J * P⁻¹

/-- Ordinary Jordan block data together with the reflexive condition `tag = tag`. -/
def JordanBridgeBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) (A : Matrix ι ι K) : Prop :=
  tag = tag ∧ JordanBlockData A

/-- The explicit Jordan block-data proposition for a finite square matrix. -/
abbrev JordanBlockTrace
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  JordanBlockData A

/-- An explicit Jordan block decomposition and conjugating matrix give Jordan similarity. -/
theorem hasJordanMatrix_of_jordanBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} :
    JordanBlockData A → HasJordanMatrix A := by
  intro hA
  rcases hA with ⟨P, J, hP, hData, hEq⟩
  rcases hData with ⟨data, _⟩
  exact ⟨P, J, hP, ⟨data⟩, hEq⟩

/-- Jordan similarity gives explicit block data for the Jordan matrix in the similarity. -/
theorem jordanBlockData_of_hasJordanMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} :
    HasJordanMatrix A → JordanBlockData A := by
  intro hA
  rcases hA with ⟨P, J, hP, hJ, hEq⟩
  rcases hJ with ⟨data⟩
  exact ⟨P, J, hP, ⟨data, trivial⟩, hEq⟩

/-- Tagged Jordan block data yield ordinary Jordan block data. -/
theorem jordanBlockData_of_jordanBridgeBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {tag : String} {A : Matrix ι ι K} :
    JordanBridgeBlockData tag A → JordanBlockData A := by
  intro hA
  exact hA.2

/-- Ordinary Jordan block data satisfy the tagged proposition for any tag. -/
theorem jordanBridgeBlockData_of_jordanBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (tag : String) {A : Matrix ι ι K} :
    JordanBlockData A → JordanBridgeBlockData tag A := by
  intro hA
  exact ⟨rfl, hA⟩

/-- Tagged Jordan block data give Jordan similarity. -/
theorem hasJordanMatrix_of_jordanBridgeBlockData
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {tag : String} {A : Matrix ι ι K} :
    JordanBridgeBlockData tag A → HasJordanMatrix A :=
  hasJordanMatrix_of_jordanBlockData ∘ jordanBlockData_of_jordanBridgeBlockData

/-- If the characteristic polynomial of the square matrix splits over the field, then the matrix
is similar to a matrix in Jordan form. -/
def Jordan_P [Field K] (x : SquareUniverse K) : Prop :=
  x.A.charpoly.Splits → HasJordanMatrix x.A

/-- Restrict the implication from characteristic polynomial splitting to Jordan similarity to
positive-dimensional square matrices. -/
def Jordan_P_sub [Field K] (x_sub : PosSquareUniverse K) : Prop :=
  Jordan_P (x_sub : SquareUniverse K)

/-- On a positive-dimensional square matrix, the restricted predicate agrees with the ambient one. -/
@[simp] theorem jordan_P_compat [Field K] (x_sub : PosSquareUniverse K) :
    Jordan_P_sub x_sub ↔ Jordan_P (x_sub : SquareUniverse K) :=
  Iff.rfl

/-- Reindex the ambient matrix while retaining its Jordan blocks and their coordinates. -/
def JordanMatrixData.reindex
    [Field K]
    {κ : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    {J : Matrix ι ι K} (d : JordanMatrixData J) (e : ι ≃ κ) :
    JordanMatrixData (Matrix.reindex e e J) := by
  refine {
    block := d.block
    fintype_block := d.fintype_block
    decEq_block := d.decEq_block
    eigenvalue := d.eigenvalue
    blockSize := d.blockSize
    blockSize_pos := d.blockSize_pos
    total_size := ?_
    blockIndexEquiv := e.symm.trans d.blockIndexEquiv
    block_form := ?_
  }
  · simpa [Fintype.card_congr e] using d.total_size
  · ext x y
    simpa [Matrix.reindex_apply] using congrFun (congrFun d.block_form x) y

/-- Jordan matrix data is invariant under index reindexing. -/
theorem isJordanMatrix_reindex
    [Field K]
    {κ : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {J : Matrix ι ι K}
    (hJ : IsJordanMatrix J) :
    IsJordanMatrix (Matrix.reindex e e J) := by
  rcases hJ with ⟨d⟩
  exact ⟨d.reindex e⟩

/--
Jordan matrix data is invariant under index reindexing, allowing the source and
target index types to live in different universes.
-/
theorem isJordanMatrix_reindex_universe
    [Field K]
    {κ : Type w} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {J : Matrix ι ι K}
    (hJ : IsJordanMatrix J) :
    IsJordanMatrix (Matrix.reindex e e J) := by
  rcases hJ with ⟨d⟩
  let blocks := ULift.{w, 0} (Fin (@Fintype.card d.block d.fintype_block))
  let finBlocks : Fintype blocks := inferInstanceAs (Fintype (ULift (Fin _)))
  let decEqBlocks : DecidableEq blocks := inferInstanceAs (DecidableEq (ULift (Fin _)))
  let eBlock : d.block ≃ blocks :=
    (@Fintype.equivFin d.block d.fintype_block).trans Equiv.ulift.symm
  let eSigma :
      ((b : d.block) × Fin (d.blockSize b)) ≃
        ((b : blocks) × Fin (d.blockSize (eBlock.symm b))) := {
    toFun x := ⟨eBlock x.1, Equiv.cast (by simp [eBlock]) x.2⟩
    invFun x := ⟨eBlock.symm x.1, x.2⟩
    left_inv := by
      intro x
      rcases x with ⟨b, i⟩
      simp [eBlock]
      exact cast_heq _ _
    right_inv := by
      intro x
      rcases x with ⟨b, i⟩
      refine Sigma.ext (eBlock.apply_symm_apply b) ?_
      exact cast_heq _ _
  }
  refine ⟨{
    block := blocks
    fintype_block := finBlocks
    decEq_block := decEqBlocks
    eigenvalue := fun b => d.eigenvalue (eBlock.symm b)
    blockSize := fun b => d.blockSize (eBlock.symm b)
    blockSize_pos := fun b => d.blockSize_pos (eBlock.symm b)
    total_size := ?_
    blockIndexEquiv :=
      e.symm.trans <|
        d.blockIndexEquiv.trans eSigma
    block_form := ?_
  }⟩
  · have hsum :
        (∑ b ∈ @Finset.univ blocks finBlocks, d.blockSize (eBlock.symm b)) =
          ∑ b ∈ @Finset.univ d.block d.fintype_block, d.blockSize b :=
      Finset.sum_equiv eBlock.symm (fun _ => by simp) (fun _ _ => rfl)
    rw [hsum, d.total_size, Fintype.card_congr e]
  · ext x y
    rcases x with ⟨bx, ix⟩
    rcases y with ⟨bY, iy⟩
    have hentry :=
      congrFun (congrFun d.block_form ⟨eBlock.symm bx, ix⟩) ⟨eBlock.symm bY, iy⟩
    change J (e.symm (e (d.blockIndexEquiv.symm ⟨eBlock.symm bx, ix⟩)))
        (e.symm (e (d.blockIndexEquiv.symm ⟨eBlock.symm bY, iy⟩))) =
      @Matrix.blockDiagonal' blocks _ _ K decEqBlocks _ (fun b =>
        jordanBlock (d.eigenvalue (eBlock.symm b)) (d.blockSize (eBlock.symm b)))
        ⟨bx, ix⟩ ⟨bY, iy⟩
    rw [e.symm_apply_apply, e.symm_apply_apply]
    by_cases h : bx = bY
    · subst bY
      simpa [Matrix.blockDiagonal'] using! hentry
    · have hne : eBlock.symm bx ≠ eBlock.symm bY := fun he => h (eBlock.symm.injective he)
      simpa [Matrix.blockDiagonal', h, hne] using! hentry

/-- Block-diagonal matrix on the lexicographic sum index used by head-tail descent. -/
noncomputable def jordanBlockDiagLex
    [Zero K] {α : Type u} {β : Type v}
    (A : Matrix α α K) (B : Matrix β β K) :
    Matrix (α ⊕ₗ β) (α ⊕ₗ β) K :=
  Matrix.reindex (sumToLexEquiv α β) (sumToLexEquiv α β)
    (Matrix.fromBlocks A 0 0 B : Matrix (α ⊕ β) (α ⊕ β) K)

/-- Block-diagonal matrices with invertible diagonal blocks are invertible. -/
lemma invertibleMatrix_blockDiag_plain
    {K : Type v} {α : Type u} {β : Type v} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P₁ : Matrix α α K} {P₂ : Matrix β β K}
    (hP₁ : InvertibleMatrix P₁) (hP₂ : InvertibleMatrix P₂) :
    InvertibleMatrix
      (Matrix.fromBlocks P₁ 0 0 P₂ : Matrix (α ⊕ β) (α ⊕ β) K) := by
  exact Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨hP₁, hP₂⟩

/-- Lexicographic block-diagonal matrices with invertible diagonal blocks are invertible. -/
lemma invertibleMatrix_blockDiag_lex
    {K : Type v} {α : Type u} {β : Type v} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P₁ : Matrix α α K} {P₂ : Matrix β β K}
    (hP₁ : InvertibleMatrix P₁) (hP₂ : InvertibleMatrix P₂) :
    InvertibleMatrix (jordanBlockDiagLex P₁ P₂) := by
  exact invertibleMatrix_reindex (sumToLexEquiv α β)
    (invertibleMatrix_blockDiag_plain hP₁ hP₂)

private theorem sum_lifted_blocks
    {α : Type u} {β : Type v} (fα : Fintype α) (fβ : Fintype β)
    (a : α → Nat) (b : β → Nat) :
    (∑ i ∈ @Finset.univ (ULift.{w} α ⊕ ULift.{w} β)
        (@instFintypeSum _ _ (@ULift.fintype _ fα) (@ULift.fintype _ fβ)),
      match i with
      | Sum.inl x => a x.down
      | Sum.inr y => b y.down) =
        (∑ x ∈ @Finset.univ α fα, a x) + (∑ y ∈ @Finset.univ β fβ, b y) := by
  rw [@Fintype.sum_sum_type _ _ _ (@ULift.fintype _ fα) (@ULift.fintype _ fβ) _]
  congr 1
  · exact Finset.sum_equiv Equiv.ulift (fun _ => by simp) (fun _ _ => rfl)
  · exact Finset.sum_equiv Equiv.ulift (fun _ => by simp) (fun _ _ => rfl)

/--
Block-diagonal Jordan matrices combine to another Jordan matrix on the
lexicographic sum index.
-/
theorem isJordanMatrix_blockDiag_lex
    [Field K]
    {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [LinearOrder α] [LinearOrder β]
    (J₁ : Matrix α α K) (J₂ : Matrix β β K)
    (h₁ : IsJordanMatrix J₁) (h₂ : IsJordanMatrix J₂) :
    IsJordanMatrix (jordanBlockDiagLex J₁ J₂) := by
  classical
  rcases h₁ with ⟨d₁⟩
  rcases h₂ with ⟨d₂⟩
  refine ⟨{
    block := ULift.{max u v, u} d₁.block ⊕ ULift.{max u v, v} d₂.block
    fintype_block :=
      @instFintypeSum _ _ (@ULift.fintype _ d₁.fintype_block) (@ULift.fintype _ d₂.fintype_block)
    decEq_block := Classical.decEq _
    eigenvalue := fun b => match b with
      | Sum.inl b => d₁.eigenvalue b.down
      | Sum.inr b => d₂.eigenvalue b.down
    blockSize := fun b => match b with
      | Sum.inl b => d₁.blockSize b.down
      | Sum.inr b => d₂.blockSize b.down
    blockSize_pos := ?_
    total_size := ?_
    blockIndexEquiv := ?_
    block_form := ?_
  }⟩
  · intro b
    cases b with
    | inl b => exact d₁.blockSize_pos b.down
    | inr b => exact d₂.blockSize_pos b.down
  · have hsum := sum_lifted_blocks.{u, v, max u v}
      d₁.fintype_block d₂.fintype_block d₁.blockSize d₂.blockSize
    rw [d₁.total_size, d₂.total_size] at hsum
    rw [Fintype.card_lex, Fintype.card_sum, ← hsum]
    apply Finset.sum_congr rfl
    intro b _
    cases b <;> rfl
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
              Fin <|
                match b with
                | Sum.inl b => d₁.blockSize b.down
                | Sum.inr b => d₂.blockSize b.down)).symm
  · ext x y
    rcases x with ⟨bx, ix⟩
    rcases y with ⟨bY, iy⟩
    cases bx with
    | inl bx =>
      cases bY with
      | inl bY =>
        have hentry :=
          congrFun (congrFun d₁.block_form ⟨bx.down, ix⟩) ⟨bY.down, iy⟩
        simpa [jordanBlockDiagLex, Matrix.reindex_apply,
          Matrix.blockDiagonal'] using! hentry
      | inr bY =>
        simp [jordanBlockDiagLex, Matrix.reindex_apply, Matrix.blockDiagonal']
    | inr bx =>
      cases bY with
      | inl bY =>
        simp [jordanBlockDiagLex, Matrix.reindex_apply, Matrix.blockDiagonal']
      | inr bY =>
        have hentry :=
          congrFun (congrFun d₂.block_form ⟨bx.down, ix⟩) ⟨bY.down, iy⟩
        simpa [jordanBlockDiagLex, Matrix.reindex_apply,
          Matrix.blockDiagonal'] using! hentry

/-- Every one-dimensional block is a Jordan matrix. -/
theorem isJordanMatrix_unit
    [Field K] (J : Matrix Unit Unit K) :
    IsJordanMatrix J := by
  refine ⟨{
    block := PUnit
    eigenvalue := fun _ => J () ()
    blockSize := fun _ => 1
    blockSize_pos := fun _ => by decide
    total_size := ?_
    blockIndexEquiv := ?_
    block_form := ?_
  }⟩
  · simp
  · exact
      { toFun := fun _ => ⟨PUnit.unit, 0⟩
        invFun := fun _ => ()
        left_inv := by
          intro x
          cases x
          rfl
        right_inv := by
          intro x
          rcases x with ⟨bx, ix⟩
          cases bx
          have hix : ix = 0 := by
            apply Fin.ext
            omega
          subst ix
          rfl }
  · ext x y
    cases x with
    | mk bx ix =>
      cases y with
      | mk bY iy =>
        cases bx
        cases bY
        have hix : ix = 0 := by
          apply Fin.ext
          omega
        have hiy : iy = 0 := by
          apply Fin.ext
          omega
        subst ix
        subst iy
        simp [jordanBlock, Matrix.reindex_apply, Matrix.blockDiagonal']

/-- A standard Jordan block is a Jordan matrix. -/
theorem isJordanMatrix_jordanBlock
    [Field K] (lam : K) (n : Nat) (hpos : 0 < n) :
    IsJordanMatrix (jordanBlock lam n) := by
  classical
  refine ⟨{
    block := PUnit
    eigenvalue := fun _ => lam
    blockSize := fun _ => n
    blockSize_pos := fun _ => hpos
    total_size := ?_
    blockIndexEquiv := (Equiv.uniqueSigma (fun _ : PUnit => Fin n)).symm
    block_form := ?_
  }⟩
  · simp
  · ext x y
    cases x with
    | mk bx ix =>
      cases y with
      | mk bY iy =>
        cases bx
        cases bY
        simp [Matrix.reindex_apply, Matrix.blockDiagonal', Equiv.uniqueSigma_apply]

/-- A standard Jordan block has a trivial Jordan similarity witness. -/
theorem hasJordanMatrix_jordanBlock
    [Field K] (lam : K) (n : Nat) (hpos : 0 < n) :
    HasJordanMatrix (jordanBlock lam n) := by
  refine ⟨1, jordanBlock lam n, invertibleMatrix_one, ?_, ?_⟩
  · exact isJordanMatrix_jordanBlock lam n hpos
  · simp

/--
A reindexed standard Jordan block is a Jordan matrix, with the block type
chosen in the target index universe.
-/
theorem isJordanMatrix_reindex_jordanBlock
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (lam : K) (n : Nat) (hpos : 0 < n) (e : ι ≃ Fin n) :
    IsJordanMatrix
      ((Matrix.reindex e.symm e.symm (jordanBlock (K := K) lam n)) :
        Matrix ι ι K) := by
  exact isJordanMatrix_reindex_universe e.symm (isJordanMatrix_jordanBlock lam n hpos)

/--
A matrix reindexed from a standard Jordan block has a trivial Jordan
similarity witness on the target index type.
-/
theorem hasJordanMatrix_reindex_jordanBlock
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (lam : K) (n : Nat) (hpos : 0 < n) (e : ι ≃ Fin n) :
    HasJordanMatrix
      ((Matrix.reindex e.symm e.symm (jordanBlock (K := K) lam n)) :
        Matrix ι ι K) := by
  refine ⟨1, ((Matrix.reindex e.symm e.symm (jordanBlock (K := K) lam n)) :
      Matrix ι ι K),
    invertibleMatrix_one, ?_, ?_⟩
  · exact isJordanMatrix_reindex_jordanBlock lam n hpos e
  · simp

/--
Jordan matrix data over `Fin n` can be transported to any equivalent target
index type.  This is the universe-changing transport needed by companion-block
leaves, where the concrete model is naturally indexed by `Fin n`.
-/
theorem isJordanMatrix_reindex_fin
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {n : Nat} (e : ι ≃ Fin n) {J : Matrix (Fin n) (Fin n) K}
    (hJ : IsJordanMatrix J) :
    IsJordanMatrix
      ((Matrix.reindex e.symm e.symm J) : Matrix ι ι K) := by
  exact isJordanMatrix_reindex_universe e.symm hJ

/--
Jordan similarity witnesses over `Fin n` can be transported to any equivalent
target index type.
-/
theorem hasJordanMatrix_reindex_fin
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {n : Nat} (e : ι ≃ Fin n) {A : Matrix (Fin n) (Fin n) K}
    (hA : HasJordanMatrix A) :
    HasJordanMatrix
      ((Matrix.reindex e.symm e.symm A) : Matrix ι ι K) := by
  rcases hA with ⟨P, J, hP, hJ, hEq⟩
  refine ⟨Matrix.reindex e.symm e.symm P,
    Matrix.reindex e.symm e.symm J, ?_, ?_, ?_⟩
  · exact invertibleMatrix_reindex e.symm hP
  · exact isJordanMatrix_reindex_fin e hJ
  · have h := congrArg (Matrix.reindex e.symm e.symm) hEq
    simpa [Matrix.submatrix_mul_equiv, Matrix.inv_reindex] using h

/-- Any matrix indexed by a one-element type is a Jordan matrix. -/
theorem isJordanMatrix_of_card_eq_one
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} (hcard : Fintype.card ι = 1) :
    IsJordanMatrix A := by
  let e : ι ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let i₀ := e.symm 0
  have hentry (i j : ι) : A i j = A i₀ i₀ := by
    have hi : i = i₀ := e.injective (Subsingleton.elim _ _)
    have hj : j = i₀ := e.injective (Subsingleton.elim _ _)
    rw [hi, hj]
  have hA : A = Matrix.reindex e.symm e.symm (jordanBlock (A i₀ i₀) 1) := by
    ext i j
    have hij : e i = e j := Subsingleton.elim _ _
    simp [Matrix.reindex_apply, jordanBlock, hij, hentry i j]
  rw [hA]
  exact isJordanMatrix_reindex_jordanBlock (A i₀ i₀) 1 (by decide) e

/-- Any matrix indexed by a one-element type has Jordan form. -/
theorem hasJordanMatrix_of_card_eq_one
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} (hcard : Fintype.card ι = 1) :
    HasJordanMatrix A := by
  refine ⟨1, A, invertibleMatrix_one, ?_, ?_⟩
  · exact isJordanMatrix_of_card_eq_one (A := A) hcard
  · simp

/-- Empty matrices have empty Jordan block data. -/
theorem isJordanMatrix_empty
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι] [IsEmpty ι]
    (J : Matrix ι ι K) :
    IsJordanMatrix J := by
  refine ⟨{
    block := ULift.{u} Empty
    eigenvalue := fun b => Empty.elim b.down
    blockSize := fun b => Empty.elim b.down
    blockSize_pos := fun b => Empty.elim b.down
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

/-- Empty matrices have a trivial Jordan similarity witness. -/
theorem base_jordan_empty
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι] [IsEmpty ι]
    (A : Matrix ι ι K) :
    HasJordanMatrix A := by
  refine ⟨1, A, invertibleMatrix_one, ?_, ?_⟩
  · exact isJordanMatrix_empty A
  · simp

/-- A Jordan matrix is trivially similar to itself. -/
theorem hasJordanMatrix_of_isJordanMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} (hA : IsJordanMatrix A) :
    HasJordanMatrix A := by
  refine ⟨1, A, invertibleMatrix_one, hA, ?_⟩
  simp

/-- Jordan similarity witnesses are invariant under index reindexing. -/
theorem hasJordanMatrix_reindex
    [Field K]
    {κ : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {A : Matrix ι ι K}
    (hA : HasJordanMatrix A) :
    HasJordanMatrix (Matrix.reindex e e A) := by
  rcases hA with ⟨P, J, hP, hJ, hEq⟩
  refine ⟨Matrix.reindex e e P, Matrix.reindex e e J, ?_, ?_, ?_⟩
  · exact invertibleMatrix_reindex e hP
  · exact isJordanMatrix_reindex e hJ
  · have h := congrArg (Matrix.reindex e e) hEq
    simpa [Matrix.submatrix_mul_equiv, Matrix.inv_reindex] using h

/--
Jordan similarity witnesses are invariant under index reindexing across
universes.
-/
theorem hasJordanMatrix_reindex_universe
    [Field K]
    {κ : Type w} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {A : Matrix ι ι K}
    (hA : HasJordanMatrix A) :
    HasJordanMatrix (Matrix.reindex e e A) := by
  rcases hA with ⟨P, J, hP, hJ, hEq⟩
  refine ⟨Matrix.reindex e e P, Matrix.reindex e e J, ?_, ?_, ?_⟩
  · exact invertibleMatrix_reindex e hP
  · exact isJordanMatrix_reindex_universe e hJ
  · have h := congrArg (Matrix.reindex e e) hEq
    simpa [Matrix.submatrix_mul_equiv, Matrix.inv_reindex] using h

/--
Block-diagonal Jordan witnesses combine over the lexicographic sum index.
-/
theorem hasJordanMatrix_blockDiag_lex
    [Field K]
    {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [LinearOrder α] [LinearOrder β]
    (A₁ : Matrix α α K) (A₂ : Matrix β β K)
    (h₁ : HasJordanMatrix A₁) (h₂ : HasJordanMatrix A₂) :
    HasJordanMatrix (jordanBlockDiagLex A₁ A₂) := by
  classical
  rcases h₁ with ⟨P₁, J₁, hP₁, hJ₁, hEq₁⟩
  rcases h₂ with ⟨P₂, J₂, hP₂, hJ₂, hEq₂⟩
  let P := jordanBlockDiagLex P₁ P₂
  let J := jordanBlockDiagLex J₁ J₂
  refine ⟨P, J, ?_, ?_, ?_⟩
  · exact invertibleMatrix_blockDiag_lex hP₁ hP₂
  · exact isJordanMatrix_blockDiag_lex J₁ J₂ hJ₁ hJ₂
  · have hdet₁ := (Matrix.isUnit_iff_isUnit_det P₁).mp hP₁
    have hdet₂ := (Matrix.isUnit_iff_isUnit_det P₂).mp hP₂
    have hPinv :
        P⁻¹ = jordanBlockDiagLex P₁⁻¹ P₂⁻¹ := by
      apply Matrix.inv_eq_right_inv
      simp [P, jordanBlockDiagLex, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv P₁ hdet₁,
        Matrix.mul_nonsing_inv P₂ hdet₂]
    rw [hPinv]
    simp [P, J, jordanBlockDiagLex, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, hEq₁, hEq₂, Matrix.mul_assoc]

/-- Transport a Jordan witness backward across an invertible similarity. -/
theorem jordan_transport_similarity
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {P A B : Matrix ι ι K}
    (hP : InvertibleMatrix P)
    (hB : B = P⁻¹ * A * P)
    (hJordanB : HasJordanMatrix B) :
    HasJordanMatrix A := by
  rcases hJordanB with ⟨S, J, hS, hJ, hBJ⟩
  refine ⟨P * S, J, ?_, hJ, ?_⟩
  · exact hP.mul hS
  · have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
    calc
      A = P * B * P⁻¹ := by
        rw [hB]
        simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.one_mul]
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.mul_one]
      _ = P * (S * J * S⁻¹) * P⁻¹ := by
        rw [hBJ]
      _ = (P * S) * J * (P * S)⁻¹ := by
        rw [Matrix.mul_inv_rev]
        simp [Matrix.mul_assoc]

/-- Characteristic polynomial is invariant under invertible similarity. -/
theorem jordan_similarity_charpoly
    [Field K] [Fintype ι] [DecidableEq ι]
    {P A : Matrix ι ι K}
    (hP : InvertibleMatrix P) :
    (P⁻¹ * A * P).charpoly = A.charpoly := by
  have h := Matrix.charpoly_units_conj' hP.unit A
  simpa [hP.unit_spec] using h

end MatDecompFormal.Instances
