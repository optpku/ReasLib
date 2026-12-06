/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Direct
import ReasLib.LinearAlgebra.Matrix.LeadingPrincipalMinors
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Reindex

/-!
# LU Nonrecursive No-Pivot Criterion

This file exposes a non-recursive public no-pivot condition for LU.  Instead of
defining the hypothesis by recursively calling itself on the Schur complement,
we quantify over the finite Schur-complement descent relation and ask that every
nontrivial descendant have a nonzero head pivot.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework
open MatDecompFormal.Components.Properties

variable {R : Type*}

section OrderIsoReadiness

variable {ι κ : Type*}

/-- An order isomorphism between nonempty finite linear orders sends the minimum to the minimum. -/
lemma headElem_orderIso_apply
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype κ] [LinearOrder κ] [Nonempty κ]
    (e : ι ≃o κ) :
    e (headElem (α := ι)) = headElem (α := κ) := by
  apply le_antisymm
  · have h := headElem_le (α := ι) (e.symm (headElem (α := κ)))
    simpa using e.monotone h
  · exact headElem_le (α := κ) (e (headElem (α := ι)))

/-- The inverse order isomorphism sends the target minimum to the source minimum. -/
@[simp] lemma orderIso_symm_apply_headElem
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype κ] [LinearOrder κ] [Nonempty κ]
    (e : ι ≃o κ) :
    e.symm (headElem (α := κ)) = headElem (α := ι) := by
  apply e.injective
  simp [headElem_orderIso_apply e]

/-- The LU tail subtype is functorial under an order isomorphism. -/
noncomputable def luTailOrderIsoOfOrderIso
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype κ] [LinearOrder κ] [Nonempty κ]
    (e : ι ≃o κ) :
    LUTailIdx ι ≃o LUTailIdx κ where
  toEquiv :=
    { toFun := fun x =>
        ⟨e x.1, by
          intro hx
          apply x.2
          apply e.injective
          simpa [headElem_orderIso_apply e] using hx⟩
      invFun := fun x =>
        ⟨e.symm x.1, by
          intro hx
          apply x.2
          have hx' := congrArg e hx
          simpa [headElem_orderIso_apply e] using hx'⟩
      left_inv := by
        intro x
        ext
        simp
      right_inv := by
        intro x
        ext
        simp }
  map_rel_iff' := by
    intro x y
    change e x.1 ≤ e y.1 ↔ x.1 ≤ y.1
    exact e.le_iff_le

/-- Simultaneous order-preserving reindexing preserves and reflects nonvanishing of the LU head pivot. -/
lemma luPivotReady_reindex_orderIso_iff
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype κ] [LinearOrder κ] [Nonempty κ]
    [Zero R]
    (e : ι ≃o κ) (A : Matrix ι ι R) :
    LUPivotReady κ (Matrix.reindex e.toEquiv e.toEquiv A) ↔
      LUPivotReady ι A := by
  simp [LUPivotReady, PLUPivotReady, Matrix.reindex_apply]

/-- The Schur slice of a reindexed matrix is the original slice reindexed by the induced tail order isomorphism. -/
lemma luSchurSlice_reindex_orderIso
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype κ] [LinearOrder κ] [Nonempty κ]
    [DivisionRing R]
    (e : ι ≃o κ) (A : Matrix ι ι R) :
    luSchurSlice κ (Matrix.reindex e.toEquiv e.toEquiv A) =
      Matrix.reindex (luTailOrderIsoOfOrderIso e).toEquiv
        (luTailOrderIsoOfOrderIso e).toEquiv (luSchurSlice ι A) := by
  ext i j
  simp [luSchurSlice, pluSchurSlice, pluHeadTailPlain,
    pluPivotLowerFactor, pluHeadInv, luTailOrderIsoOfOrderIso,
    Matrix.reindex_apply, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
    Matrix.mul_apply]

/-- Recursive LU pivot-readiness is invariant under order-preserving reindexing. -/
theorem luRecursivePivotReady_reindex_orderIso
    [DivisionRing R]
    {α β : Type*}
    [Fintype α] [DecidableEq α] [LinearOrder α]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    (e : α ≃o β) {A : Matrix α α R}
    (hA : LURecursivePivotReady A) :
    LURecursivePivotReady (Matrix.reindex e.toEquiv e.toEquiv A) := by
  classical
  by_cases hbase : Fintype.card α ≤ 1
  · have hcard_eq : Fintype.card α = Fintype.card β :=
      Fintype.card_congr e.toEquiv
    have hbase' : Fintype.card β ≤ 1 := by
      rwa [← hcard_eq]
    exact luRecursivePivotReady_of_card_le_one
      (A := Matrix.reindex e.toEquiv e.toEquiv A) hbase'
  · have hcard : 1 < Fintype.card α := Nat.lt_of_not_ge hbase
    have hcard_eq : Fintype.card α = Fintype.card β :=
      Fintype.card_congr e.toEquiv
    have hbase' : ¬ Fintype.card β ≤ 1 := by
      intro hκ
      exact hbase (by rwa [hcard_eq])
    have hcard' : 1 < Fintype.card β := by
      rwa [hcard_eq] at hcard
    have hα : Nonempty α := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
    have hα' : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have hβ : Nonempty β := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard')
    have hβ' : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp hcard'
    rcases (@luRecursivePivotReady_step_iff R _ α _ _ _ hα hα' A hbase).1 hA with
      ⟨hPivot, hTail⟩
    refine (@luRecursivePivotReady_step_iff R _ β _ _ _ hβ hβ'
      (Matrix.reindex e.toEquiv e.toEquiv A) hbase').2 ?_
    constructor
    · exact (@luPivotReady_reindex_orderIso_iff R α β _ _ hα _ _ hβ _ e A).2 hPivot
    · rw [@luSchurSlice_reindex_orderIso R α β _ _ hα _ _ hβ _ e A]
      exact luRecursivePivotReady_reindex_orderIso
        (@luTailOrderIsoOfOrderIso α β _ _ hα _ _ hβ e) hTail
termination_by Fintype.card α
decreasing_by
  classical
  have hcard : 1 < Fintype.card α := Nat.lt_of_not_ge hbase
  have hα : Nonempty α := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  have hlt : Fintype.card (@LUTailIdx α _ _ hα) < Fintype.card α := by
    simpa [LUTailIdx, PLUTailIdx] using
      (Fintype.card_subtype_lt
        (p := fun a : α => a ≠ @headElem α _ _ hα)
        (x := @headElem α _ _ hα)
        (by simp))
  exact hlt

end OrderIsoReadiness

section ReindexLU

variable {ι κ : Type*} [Semiring R]
variable [Fintype ι] [DecidableEq ι] [LinearOrder ι]
variable [Fintype κ] [DecidableEq κ] [LinearOrder κ]

/-- LU witnesses transport across order-preserving reindexing. -/
theorem hasLU_reindex_orderIso
    (e : ι ≃o κ) {A : Matrix ι ι R} (hA : HasLU A) :
    HasLU (Matrix.reindex e.toEquiv e.toEquiv A) := by
  rcases hA with ⟨⟨L, U⟩, ⟨hL, hU⟩, hEq⟩
  refine ⟨(Matrix.reindex e.toEquiv e.toEquiv L,
    Matrix.reindex e.toEquiv e.toEquiv U), ?_, ?_⟩
  · constructor
    · exact (Components.Properties.isUnitLowerTriangular_reindex
        (e := e.toEquiv) (h_mono := e.strictMono) (A := L)).1 hL
    · exact (isUpperTriangular_reindex
        (e := e.toEquiv) (h_mono := e.strictMono) (A := U)).1 hU
  · change Matrix.reindex e.toEquiv e.toEquiv A =
      Matrix.reindex e.toEquiv e.toEquiv L *
        Matrix.reindex e.toEquiv e.toEquiv U
    rw [hEq]
    exact (Matrix.submatrix_mul_equiv L U e.symm e.symm.toEquiv e.symm).symm

end ReindexLU

/-- The least index of `Fin (n + 1)` is zero. -/
@[simp] lemma headElem_fin_succ (n : Nat) :
    headElem (α := Fin (n + 1)) = 0 := by
  apply le_antisymm
  · exact headElem_le (α := Fin (n + 1)) 0
  · exact Fin.zero_le _

section FinLUSchurSlice

variable [Field R]

/-- For a nonempty `Fin`-indexed matrix, LU head-pivot readiness is equivalent to
nonvanishing of the order-one leading principal minor. -/
lemma luPivotReady_iff_leadingPrincipalMinor_one_ne_zero
    {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    LUPivotReady (Fin (n + 1)) A ↔
      Matrix.leadingPrincipalMinor A 1 (Nat.succ_le_succ (Nat.zero_le n)) ≠ 0 := by
  rw [Matrix.leadingPrincipalMinor_one_eq_head_det]
  rw [Matrix.det_eq_elem_of_subsingleton _ ()]
  simp [LUPivotReady, PLUPivotReady, Matrix.toBlocks₁₁, Matrix.reindex_apply]

/-- Reindex the project tail subtype for `Fin (n + 1)` back to `Fin n`. -/
noncomputable def luFinTailEquiv (n : Nat) :
    LUTailIdx (Fin (n + 1)) ≃ Fin n :=
  (Equiv.subtypeEquivRight
      (fun x : Fin (n + 1) => by simp [headElem_fin_succ])).trans
    ((finSuccAboveOrderIso (0 : Fin (n + 1))).symm.toEquiv)

/-- The LU tail of `Fin (n + 1)` identifies in order with the subtype of nonzero indices. -/
noncomputable def luFinTailCastOrderIso (n : Nat) :
    LUTailIdx (Fin (n + 1)) ≃o { x : Fin (n + 1) // x ≠ 0 } where
  toEquiv := Equiv.subtypeEquivRight
    (fun x : Fin (n + 1) => by simp [headElem_fin_succ])
  map_rel_iff' := by
    intro _ _
    rfl

/-- The project tail subtype for `Fin (n + 1)` is order-isomorphic to `Fin n`. -/
noncomputable def luFinTailOrderIso (n : Nat) :
    LUTailIdx (Fin (n + 1)) ≃o Fin n :=
  (luFinTailCastOrderIso n).trans
    (finSuccAboveOrderIso (0 : Fin (n + 1))).symm

/--
The project `luSchurSlice` on `Fin (n + 1)` agrees, after the canonical tail
reindexing, with the head-tail Schur complement used in the leading-minor
formula.
-/
theorem reindex_luSchurSlice_fin_eq_headTailSchurComplement
    {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    [Invertible
      (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A).toBlocks₁₁] :
    Matrix.reindex (luFinTailEquiv n) (luFinTailEquiv n)
        (luSchurSlice (Fin (n + 1)) A) =
      Matrix.headTailSchurComplement
        (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A) := by
  rw [Matrix.headTailSchurComplement, Matrix.invOf_eq_nonsing_inv]
  ext i j
  simp [luFinTailEquiv, luSchurSlice, pluSchurSlice, pluHeadTailPlain,
    pluPivotLowerFactor, pluHeadInv,
    Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₁₁,
    Matrix.reindex_apply, Matrix.mul_apply, finSuccAboveOrderIso_apply, Ring.inverse_eq_inv]

/--
The leading-principal-minor criterion implies the recursive readiness consumed
by the LU descent framework.  The proof only builds readiness data; LU factors
are constructed later by the framework theorem.
-/
theorem luRecursivePivotReady_of_nonzeroProperLeadingPrincipalMinors
    {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (hA : Matrix.HasNonzeroProperLeadingPrincipalMinors A) :
    LURecursivePivotReady A := by
  classical
  induction n with
  | zero =>
      exact luRecursivePivotReady_of_card_le_one
        (A := A) (by simp)
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        exact luRecursivePivotReady_of_card_le_one
          (A := A) (by simp)
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hbase : ¬ Fintype.card (Fin (n + 1)) ≤ 1 := by
          simpa using hn
        have hNontrivial : Nontrivial (Fin (n + 1)) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hnpos)
        refine (@luRecursivePivotReady_step_iff R _ (Fin (n + 1)) _ _ _
          inferInstance hNontrivial A hbase).2 ?_
        let Aht : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) R :=
          Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A
        have hHeadDet : Aht.toBlocks₁₁.det ≠ 0 := by
          simpa [Aht] using
            Matrix.head_det_ne_zero_of_nonzeroProperLeadingPrincipalMinors (A := A) hA hnpos
        let headInvertible : Invertible Aht.toBlocks₁₁ :=
          Matrix.invertibleOfIsUnitDet Aht.toBlocks₁₁
            (isUnit_iff_ne_zero.mpr hHeadDet)
        let S := @Matrix.headTailSchurComplement R (Fin n) _ Aht headInvertible
        have hSchurMinors : Matrix.HasNonzeroProperLeadingPrincipalMinors S :=
          @Matrix.schur_nonzeroProperLeadingPrincipalMinors R _ n A hA headInvertible
        have hSchurReady : LURecursivePivotReady S :=
          ih S hSchurMinors
        have hTailReady :
            LURecursivePivotReady (luSchurSlice (Fin (n + 1)) A) := by
          have hReindexedReady :
              LURecursivePivotReady
                (Matrix.reindex (luFinTailOrderIso n).symm.toEquiv
                  (luFinTailOrderIso n).symm.toEquiv
                  S) :=
            luRecursivePivotReady_reindex_orderIso
              (e := (luFinTailOrderIso n).symm)
              (A := S) hSchurReady
          have hSchurEqOrder :
              Matrix.reindex (luFinTailOrderIso n).toEquiv
                  (luFinTailOrderIso n).toEquiv
                  (luSchurSlice (Fin (n + 1)) A) =
                S := by
            exact @reindex_luSchurSlice_fin_eq_headTailSchurComplement R _ n A headInvertible
          have hTailMatrix :
              Matrix.reindex (luFinTailOrderIso n).symm.toEquiv
                (luFinTailOrderIso n).symm.toEquiv
                  S =
                luSchurSlice (Fin (n + 1)) A := by
            exact Framework.reindex_symm_eq_of_reindex_eq
              (e := (luFinTailOrderIso n).toEquiv) hSchurEqOrder
          rwa [hTailMatrix] at hReindexedReady
        constructor
        · exact (luPivotReady_iff_leadingPrincipalMinor_one_ne_zero (n := n) A).2
            (hA 1 Nat.succ_pos' (Nat.succ_lt_succ hnpos))
        · exact hTailReady

end FinLUSchurSlice


/-- One Schur-complement descent step in the LU no-pivot strategy. -/
noncomputable def LUSchurStep [DivisionRing R]
    (x y : SquareUniverse R) : Prop :=
  ∃ hcard : 1 < Fintype.card x.ι,
    y = SquareUniverse.ofMatrix
      (@luSchurSlice R x.ι _ _
        (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)) _ _ x.A)

/-- The current matrix has a nonzero LU head pivot whenever it is nontrivial. -/
def LUSchurPivotNonzero [Zero R] (x : SquareUniverse R) : Prop :=
  ∀ hcard : 1 < Fintype.card x.ι,
    @LUPivotReady R x.ι _ _
      (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)) _ x.A

/--
Non-recursive no-pivot condition from a universe object: every matrix reachable
by zero or more LU Schur-complement steps has a nonzero head pivot if its
dimension is at least two.
-/
noncomputable def HasNonzeroLUSchurPivotsFrom [DivisionRing R]
    (x₀ : SquareUniverse R) : Prop :=
  ∀ x, Relation.ReflTransGen (LUSchurStep (R := R)) x₀ x →
    LUSchurPivotNonzero x

/--
Non-recursive no-pivot condition for a concrete matrix: all Schur-complement
descendants encountered by the no-pivot LU descent have nonzero head pivots.
-/
noncomputable def HasNonzeroLUSchurPivots [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R) : Prop :=
  HasNonzeroLUSchurPivotsFrom (SquareUniverse.ofMatrix A)

/-- A square state is recursively LU pivot-ready if every reachable state of
dimension at least two has a nonzero head pivot. -/
theorem luRecursivePivotReady_of_nonzeroLUSchurPivotsFrom
    [DivisionRing R]
    (x : SquareUniverse R)
    (h : HasNonzeroLUSchurPivotsFrom x) :
    LURecursivePivotReady x.A := by
  classical
  by_cases hbase : Fintype.card x.ι ≤ 1
  · exact luRecursivePivotReady_of_card_le_one (A := x.A) hbase
  · have hcard : 1 < Fintype.card x.ι := Nat.lt_of_not_ge hbase
    have hι : Nonempty x.ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
    have hNontrivial : Nontrivial x.ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
    refine (@luRecursivePivotReady_step_iff R _ x.ι _ _ _ hι hNontrivial x.A hbase).2 ?_
    constructor
    · exact h x Relation.ReflTransGen.refl hcard
    · let y : SquareUniverse R :=
        SquareUniverse.ofMatrix (@luSchurSlice R x.ι _ _ hι _ _ x.A)
      have hxy : LUSchurStep (R := R) x y := by
        exact ⟨hcard, rfl⟩
      have hy : HasNonzeroLUSchurPivotsFrom y := by
        intro z hz
        exact h z (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single hxy) hz)
      exact luRecursivePivotReady_of_nonzeroLUSchurPivotsFrom y hy
termination_by Fintype.card x.ι
decreasing_by
  classical
  have hcard : 1 < Fintype.card x.ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty x.ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  have hlt : Fintype.card (@LUTailIdx x.ι _ _ hι) < Fintype.card x.ι := by
    simpa [LUTailIdx, PLUTailIdx] using
      (Fintype.card_subtype_lt
        (p := fun a : x.ι => a ≠ @headElem x.ι _ _ hι)
        (x := @headElem x.ι _ _ hι)
        (by simp))
  change Fintype.card (@LUTailIdx x.ι _ _ hι) < Fintype.card x.ι
  exact hlt

/-- A matrix with nonzero head pivots throughout Schur descent is recursively LU pivot-ready. -/
theorem luRecursivePivotReady_of_nonzeroLUSchurPivots
    [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R}
    (hA : HasNonzeroLUSchurPivots A) :
    LURecursivePivotReady A := by
  exact luRecursivePivotReady_of_nonzeroLUSchurPivotsFrom (SquareUniverse.ofMatrix A) hA

/-- Recursive LU pivot readiness passes to every state reachable by Schur descent. -/
theorem luRecursivePivotReady_of_reachable
    [DivisionRing R]
    {x y : SquareUniverse R}
    (hxy : Relation.ReflTransGen (LUSchurStep (R := R)) x y)
    (hx : LURecursivePivotReady x.A) :
    LURecursivePivotReady y.A := by
  classical
  induction hxy with
  | refl =>
      exact hx
  | @tail b c hxb hbc ih =>
      have hb : LURecursivePivotReady b.A := ih
      rcases hbc with ⟨hcard, rfl⟩
      have hbase : ¬ Fintype.card b.ι ≤ 1 := by
        exact Nat.not_le_of_gt hcard
      have hι : Nonempty b.ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
      have hNontrivial : Nontrivial b.ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
      exact ((@luRecursivePivotReady_step_iff R _ b.ι _ _ _ hι hNontrivial b.A hbase).1 hb).2

/-- Every state of dimension at least two reachable from a recursively LU
pivot-ready state has a nonzero head pivot. -/
theorem nonzeroLUSchurPivotsFrom_of_recursivePivotReady
    [DivisionRing R]
    (x : SquareUniverse R)
    (h : LURecursivePivotReady x.A) :
    HasNonzeroLUSchurPivotsFrom x := by
  classical
  intro y hxy hcard
  have hy : LURecursivePivotReady y.A :=
    luRecursivePivotReady_of_reachable hxy h
  have hbase : ¬ Fintype.card y.ι ≤ 1 := by
    exact Nat.not_le_of_gt hcard
  have hι : Nonempty y.ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  have hNontrivial : Nontrivial y.ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact ((@luRecursivePivotReady_step_iff R _ y.ι _ _ _ hι hNontrivial y.A hbase).1 hy).1

/-- A recursively LU pivot-ready matrix has nonzero head pivots throughout Schur descent. -/
theorem nonzeroLUSchurPivots_of_recursivePivotReady
    [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R}
    (hA : LURecursivePivotReady A) :
    HasNonzeroLUSchurPivots A := by
  simpa [HasNonzeroLUSchurPivots] using
    nonzeroLUSchurPivotsFrom_of_recursivePivotReady
      (SquareUniverse.ofMatrix A) hA

/--
The Schur-descendant no-pivot API is equivalent to the internal recursive
pivot-readiness predicate consumed by the descent driver.
-/
theorem hasNonzeroLUSchurPivots_iff_recursivePivotReady
    [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} :
    HasNonzeroLUSchurPivots A ↔ LURecursivePivotReady A :=
  ⟨luRecursivePivotReady_of_nonzeroLUSchurPivots,
    nonzeroLUSchurPivots_of_recursivePivotReady⟩

/--
The determinant-style recursive criterion and the Schur-descendant criterion
describe the same no-pivot LU inputs.
-/
theorem hasNoZeroLUPivots_iff_nonzeroLUSchurPivots
    [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} :
    HasNoZeroLUPivots A ↔ HasNonzeroLUSchurPivots A := by
  rw [hasNoZeroLUPivots_iff_recursivePivotReady,
    hasNonzeroLUSchurPivots_iff_recursivePivotReady]


/--
The non-recursive Schur-descendant pivot criterion implies the existing
determinant-style recursive public criterion.
-/
theorem hasNoZeroLUPivots_of_nonzeroLUSchurPivots
    [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R}
    (hA : HasNonzeroLUSchurPivots A) :
    HasNoZeroLUPivots A :=
  (hasNoZeroLUPivots_iff_recursivePivotReady (A := A)).2
    (luRecursivePivotReady_of_nonzeroLUSchurPivots hA)

end MatDecompFormal.Instances
