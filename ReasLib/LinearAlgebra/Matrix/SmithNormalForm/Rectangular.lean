/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Equiv.Fin.Basic
public import ReasLib.LinearAlgebra.Matrix.ColumnPadding
public import ReasLib.LinearAlgebra.Matrix.EntrywiseDvd
public import ReasLib.LinearAlgebra.Matrix.RankNormalForm

/-!
# Rectangular Smith normal form

Finite pivot data records the support of a rectangular diagonal matrix. In
Smith normal form the pivot entries are ordered by an adjacent divisibility
chain. Two-sided invertible multiplication gives the associated attainability
predicates.
-/

@[expose] public section

universe u v

namespace MatDecompFormal.Instances

open Matrix

variable {R : Type v} {m n : Type u}

/-- Rectangular diagonal data indexed by a finite type, with pivots in distinct rows
and columns and zero entries outside the paired positions. -/
structure SmithDiagonalData
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n R) where
  r : Type u
  fintype_r : Fintype r
  row : r → m
  col : r → n
  diag : r → R
  row_injective : Function.Injective row
  col_injective : Function.Injective col
  entry_diag : ∀ k, D (row k) (col k) = diag k
  entry_zero : ∀ i j, (∀ k, row k ≠ i ∨ col k ≠ j) → D i j = 0

/-- A matrix has rectangular diagonal shape if it admits finite paired pivot data. -/
def IsSmithDiagonalForm
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n R) : Prop :=
  Nonempty (SmithDiagonalData D)

/-- A matrix has attainable diagonal form if invertible left and right factors take it to rectangular diagonal shape. -/
def HasSmithDiagonalForm
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) : Prop :=
  ∃ P : Matrix m m R, ∃ Q : Matrix n n R, ∃ D : Matrix m n R,
    GaussInvertibleMatrix P ∧
    GaussInvertibleMatrix Q ∧
    IsSmithDiagonalForm D ∧
    D = P * A * Q

/-- Rectangular diagonal data with an enumeration of the pivots in which each pivot
entry divides the next one. -/
structure SmithNormalFormData
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n R) where
  r : Type u
  fintype_r : Fintype r
  order : Fin (@Fintype.card r fintype_r) ≃ r
  row : r → m
  col : r → n
  diag : r → R
  row_injective : Function.Injective row
  col_injective : Function.Injective col
  entry_diag : ∀ k, D (row k) (col k) = diag k
  entry_zero : ∀ i j, (∀ k, row k ≠ i ∨ col k ≠ j) → D i j = 0
  divides_chain : ∀ k : Fin (@Fintype.card r fintype_r),
    (hnext : (k : Nat) + 1 < @Fintype.card r fintype_r) →
      diag (order k) ∣ diag (order ⟨(k : Nat) + 1, hnext⟩)

namespace SmithNormalFormData

/-- The number of ordered pivots, computed using the finite structure stored in the data. -/
abbrev card
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {D : Matrix m n R} (data : SmithNormalFormData D) : Nat :=
  @Fintype.card data.r data.fintype_r

/-- A matrix with Smith normal form data and no pivots is zero. -/
lemma eq_zero_of_card_eq_zero
    {R : Type u} [Semiring R]
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {D : Matrix m n R} (data : SmithNormalFormData D)
    (hcard : data.card = 0) :
    D = 0 := by
  classical
  ext i j
  apply data.entry_zero
  intro k
  have hEmpty : IsEmpty data.r :=
    (@Fintype.card_eq_zero_iff data.r data.fintype_r).mp hcard
  exact (hEmpty.false k).elim

/-- The first pivot of nonempty Smith normal form data divides every pivot. -/
lemma first_dvd
    {R : Type u} [CommSemiring R]
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {D : Matrix m n R} (data : SmithNormalFormData D)
    (hcard : 0 < data.card)
    (j : Fin (data.card)) :
    data.diag (data.order ⟨0, hcard⟩) ∣ data.diag (data.order j) := by
  classical
  have h :
      ∀ t (ht : t < data.card),
        data.diag (data.order ⟨0, hcard⟩) ∣
          data.diag (data.order ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero =>
        intro ht
        exact dvd_rfl
    | succ t ih =>
        intro ht
        have htprev : t < data.card := Nat.lt_of_succ_lt ht
        exact dvd_trans (ih htprev) (data.divides_chain ⟨t, htprev⟩ ht)
  exact h j.1 j.2

/-- Enumerate a finite pivot type using the inverse of its equivalence with a finite ordinal. -/
noncomputable def defaultOrder (r : Type u) [Fintype r] :
    Fin (Fintype.card r) ≃ r :=
  (Fintype.equivFin r).symm

/-- Extend a finite enumeration by prepending the new `none` index. -/
noncomputable def consOrder {r : Type u} [Fintype r]
    (order : Fin (Fintype.card r) ≃ r) :
    Fin (Fintype.card (Option r)) ≃ Option r :=
  (finCongr (Fintype.card_option (α := r))).trans
    ((finSuccEquiv (Fintype.card r)).trans (Equiv.optionCongr order))

/-- The initial index of the extended enumeration selects `none`. -/
@[simp] lemma consOrder_zero {r : Type u} [Fintype r]
    (order : Fin (Fintype.card r) ≃ r)
    (h : 0 < Fintype.card (Option r)) :
    consOrder order ⟨0, h⟩ = none := by
  simp [consOrder]

/-- A successor index in the extended enumeration selects the corresponding original index. -/
lemma consOrder_succ {r : Type u} [Fintype r]
    (order : Fin (Fintype.card r) ≃ r)
    (k : Fin (Fintype.card r))
    (h : (k : Nat) + 1 < Fintype.card (Option r)) :
    consOrder order ⟨(k : Nat) + 1, h⟩ = some (order k) := by
  have hcast :
      (finCongr (Fintype.card_option (α := r)) ⟨(k : Nat) + 1, h⟩) = k.succ := by
    ext
    simp [finCongr]
  simp [consOrder, hcast]

end SmithNormalFormData

/-- A rectangular matrix is in Smith normal form if it admits ordered diagonal data with adjacent divisibility. -/
def IsSmithNormalForm
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n R) : Prop :=
  Nonempty (SmithNormalFormData D)

/-- Forget the pivot enumeration and divisibility chain, keeping the same rectangular diagonal data. -/
noncomputable def SmithNormalFormData.toDiagonalData
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {D : Matrix m n R} (data : SmithNormalFormData D) :
    SmithDiagonalData D where
  r := data.r
  fintype_r := data.fintype_r
  row := data.row
  col := data.col
  diag := data.diag
  row_injective := data.row_injective
  col_injective := data.col_injective
  entry_diag := data.entry_diag
  entry_zero := data.entry_zero

/-- A matrix in Smith normal form has rectangular diagonal shape. -/
theorem isSmithDiagonalForm_of_smith
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {D : Matrix m n R} (hD : IsSmithNormalForm D) :
    IsSmithDiagonalForm D := by
  rcases hD with ⟨data⟩
  exact ⟨data.toDiagonalData⟩

/-- A matrix `A` has attainable Smith normal form if `D = P * A * Q` for some
invertible `P` and `Q` and some Smith-normal matrix `D`. -/
def HasSmithNormalForm
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) : Prop :=
  ∃ P : Matrix m m R, ∃ Q : Matrix n n R, ∃ D : Matrix m n R,
    GaussInvertibleMatrix P ∧
    GaussInvertibleMatrix Q ∧
    IsSmithNormalForm D ∧
    D = P * A * Q

/-- Invertible factors attaining Smith normal form also attain rectangular diagonal form. -/
theorem hasSmithDiagonalForm_of_smith
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R} (hA : HasSmithNormalForm A) :
    HasSmithDiagonalForm A := by
  rcases hA with ⟨P, Q, D, hP, hQ, hD, hEq⟩
  exact ⟨P, Q, D, hP, hQ, isSmithDiagonalForm_of_smith hD, hEq⟩

/-- A zero matrix has Smith data with an empty pivot index type. -/
noncomputable def smithNormalFormData_zero
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n R) (hD : D = 0) :
    SmithNormalFormData D where
  r := ULift Empty
  fintype_r := inferInstance
  order := SmithNormalFormData.defaultOrder (ULift Empty)
  row := fun k => Empty.elim k.down
  col := fun k => Empty.elim k.down
  diag := fun k => Empty.elim k.down
  row_injective := by intro k; cases k.down
  col_injective := by intro k; cases k.down
  entry_diag := by intro k; cases k.down
  entry_zero := by
    intro i j _h
    simp [hD]
  divides_chain := by
    intro k
    cases (SmithNormalFormData.defaultOrder (ULift Empty) k).down

/-- The zero matrix is in Smith normal form with an empty pivot family. -/
lemma isSmithNormalForm_zero
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    IsSmithNormalForm (0 : Matrix m n R) :=
  ⟨smithNormalFormData_zero 0 rfl⟩

/-- Zero matrices have a trivial Smith witness. -/
theorem hasSmithNormalForm_zero
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    HasSmithNormalForm (0 : Matrix m n R) := by
  refine ⟨1, 1, 0, gaussInvertibleMatrix_one, gaussInvertibleMatrix_one,
    isSmithNormalForm_zero, ?_⟩
  simp

/-- Every matrix with an empty row type attains Smith normal form. -/
theorem base_smith_empty_rows
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [IsEmpty m] (A : Matrix m n R) :
    HasSmithNormalForm A := by
  rw [gauss_matrix_eq_zero_of_isEmpty_rows A]
  exact hasSmithNormalForm_zero

/-- Every matrix with an empty column type attains Smith normal form. -/
theorem base_smith_empty_cols
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [IsEmpty n] (A : Matrix m n R) :
    HasSmithNormalForm A := by
  rw [gauss_matrix_eq_zero_of_isEmpty_cols A]
  exact hasSmithNormalForm_zero

/-- Reindexing preserves Smith normal form. -/
theorem isSmithNormalForm_reindex
    [Semiring R] {m' n' : Type u}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {D : Matrix m n R}
    (hD : IsSmithNormalForm D) :
    IsSmithNormalForm (Matrix.reindex em en D) := by
  rcases hD with ⟨data⟩
  refine ⟨{
    r := data.r
    fintype_r := data.fintype_r
    order := data.order
    row := fun k => em (data.row k)
    col := fun k => en (data.col k)
    diag := data.diag
    row_injective := ?_
    col_injective := ?_
    entry_diag := ?_
    entry_zero := ?_
    divides_chain := data.divides_chain
  }⟩
  · intro a b h
    exact data.row_injective (em.injective h)
  · intro a b h
    exact data.col_injective (en.injective h)
  · intro k
    simpa [Matrix.reindex_apply] using data.entry_diag k
  · intro i j h
    have hzero := data.entry_zero (em.symm i) (en.symm j) ?_
    · simpa [Matrix.reindex_apply] using hzero
    · intro k
      specialize h k
      rcases h with hrow | hcol
      · exact Or.inl (fun hk => hrow (by simp [hk]))
      · exact Or.inr (fun hk => hcol (by simp [hk]))

/-- Reindexing preserves Smith witnesses. -/
theorem hasSmithNormalForm_reindex
    [Semiring R] {m' n' : Type u}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') {A : Matrix m n R}
    (hA : HasSmithNormalForm A) :
    HasSmithNormalForm (Matrix.reindex em en A) := by
  rcases hA with ⟨P, Q, D, hP, hQ, hD, hEq⟩
  refine ⟨Matrix.reindex em em P, Matrix.reindex en en Q,
    Matrix.reindex em en D, gaussInvertibleMatrix_reindex em hP,
    gaussInvertibleMatrix_reindex en hQ,
    isSmithNormalForm_reindex em en hD, ?_⟩
  have hEq' := congrArg (Matrix.reindex em en) hEq
  simpa [Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hEq'

/-- Rank-normal-form data gives Smith data with the same pivot positions and all pivot entries equal to `1`. -/
noncomputable def smithNormalFormData_of_gaussRankBlockData
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {G : Matrix m n R} (data : GaussRankBlockData G) :
    SmithNormalFormData G where
  r := data.r
  fintype_r := data.fintype_r
  order := @SmithNormalFormData.defaultOrder data.r data.fintype_r
  row := data.row
  col := data.col
  diag := fun _ => 1
  row_injective := data.row_injective
  col_injective := data.col_injective
  entry_diag := by
    intro k
    simpa using data.entry_one k
  entry_zero := by
    intro i j h
    exact data.entry_zero i j h
  divides_chain := by
    intro k hnext
    exact one_dvd _

/-- Rank normal form is a special case of the Smith predicate. -/
theorem isSmithNormalForm_of_gauss
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {G : Matrix m n R} (hG : IsGaussRankNormalForm G) :
    IsSmithNormalForm G := by
  rcases hG with ⟨data⟩
  exact ⟨smithNormalFormData_of_gaussRankBlockData data⟩

/-- A Gauss/rank-normal-form witness gives a Smith normal-form witness. -/
theorem hasSmithNormalForm_of_gauss
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R} (hA : HasGaussRankNormalForm A) :
    HasSmithNormalForm A := by
  rcases hA with ⟨P, Q, G, hP, hQ, hG, hEq⟩
  exact ⟨P, Q, G, hP, hQ, isSmithNormalForm_of_gauss hG, hEq⟩

/-- Transport a Smith witness across a two-sided invertible transformation. -/
theorem smith_transport_twoSidedUnits
    [Semiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P₀ : Matrix m m R) (Q₀ : Matrix n n R)
    (A B : Matrix m n R)
    (hP₀ : GaussInvertibleMatrix P₀) (hQ₀ : GaussInvertibleMatrix Q₀)
    (hB : B = P₀ * A * Q₀)
    (hNF : HasSmithNormalForm B) :
    HasSmithNormalForm A := by
  rcases hNF with ⟨PB, QB, D, hPB, hQB, hD, hEqB⟩
  refine ⟨PB * P₀, Q₀ * QB, D, hPB.mul hP₀, hQ₀.mul hQB, hD, ?_⟩
  calc
    D = PB * B * QB := hEqB
    _ = PB * (P₀ * A * Q₀) * QB := by rw [hB]
    _ = (PB * P₀) * A * (Q₀ * QB) := by simp [Matrix.mul_assoc]

section BlockLift

variable [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem consOrder_divides_chain {r : Type u} [Fintype r]
    (d : R) (order : Fin (Fintype.card r) ≃ r) (diag : r → R)
    (hhead : ∀ k, d ∣ diag k)
    (hchain : ∀ k : Fin (Fintype.card r), ∀ hnext : (k : Nat) + 1 < Fintype.card r,
      diag (order k) ∣ diag (order ⟨(k : Nat) + 1, hnext⟩)) :
    ∀ k : Fin (Fintype.card (Option r)), ∀ hnext : (k : Nat) + 1 < Fintype.card (Option r),
      (SmithNormalFormData.consOrder order k).elim d diag ∣
        (SmithNormalFormData.consOrder order ⟨(k : Nat) + 1, hnext⟩).elim d diag := by
  intro k hnext
  let entry (j : Fin (Fintype.card (Option r))) :=
    (SmithNormalFormData.consOrder order j).elim d diag
  change entry k ∣ entry ⟨(k : Nat) + 1, hnext⟩
  let e : Fin (Fintype.card (Option r)) ≃
      Fin (Fintype.card r + 1) :=
    finCongr (Fintype.card_option (α := r))
  have hOrderZero : SmithNormalFormData.consOrder order (e.symm 0) = none := by
    change (Equiv.optionCongr order) (finSuccEquiv _ (e (e.symm 0))) = _
    rw [Equiv.apply_symm_apply, finSuccEquiv_zero]
    rfl
  have hOrderSucc (j : Fin (Fintype.card r)) :
      SmithNormalFormData.consOrder order (e.symm j.succ) = some (order j) := by
    change (Equiv.optionCongr order) (finSuccEquiv _ (e (e.symm j.succ))) = _
    rw [Equiv.apply_symm_apply, finSuccEquiv_succ]
    rfl
  have hkval : (e k : Nat) = (k : Nat) := by
    simp [e, finCongr]
  have hnext' : (e k : Nat) + 1 < Fintype.card r + 1 := by
    simpa [e, finCongr] using hnext
  cases hcase : e k using Fin.cases with
  | zero =>
      have hkval0 : (k : Nat) = 0 := by
        rw [← hkval, hcase]
        rfl
      have hk : k = e.symm 0 := by
        apply e.injective
        simp [hcase]
      have htail0 : 0 < Fintype.card r := by
        have hnext0 : 0 + 1 < Fintype.card r + 1 := by
          simpa [hcase] using hnext'
        exact Nat.succ_lt_succ_iff.mp hnext0
      have hnext_eq :
          (⟨(k : Nat) + 1, hnext⟩ : Fin (Fintype.card (Option r))) =
            e.symm (Fin.succ ⟨0, htail0⟩) := by
        apply e.injective
        ext
        simp [e, finCongr, hkval0]
      rw [hnext_eq, hk]
      simpa only [entry, hOrderZero, hOrderSucc, Option.elim] using hhead (order ⟨0, htail0⟩)
  | succ ktail =>
      have hkvalSucc : (k : Nat) = (ktail : Nat) + 1 := by
        rw [← hkval, hcase]
        simp [Fin.val_succ]
      have hk : k = e.symm (Fin.succ ktail) := by
        apply e.injective
        simp [hcase]
      have htail : (ktail : Nat) + 1 < Fintype.card r := by
        have hnextSucc : (ktail : Nat) + 1 + 1 < Fintype.card r + 1 := by
          simpa [hcase, Fin.val_succ, Nat.add_assoc] using hnext'
        exact Nat.succ_lt_succ_iff.mp (by
          simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hnextSucc)
      have hnext_eq :
          (⟨(k : Nat) + 1, hnext⟩ : Fin (Fintype.card (Option r))) =
            e.symm (Fin.succ ⟨(ktail : Nat) + 1, htail⟩) := by
        apply e.injective
        ext
        simp [e, finCongr, hkvalSucc, Nat.add_assoc]
      rw [hnext_eq, hk]
      simpa only [entry, hOrderSucc, Option.elim] using
        hchain ktail htail

/-- Prepend a pivot that divides every entry of the tail to its Smith data. -/
noncomputable def smithNormalFormData_blockDiag
    (d : R) {D : Matrix m n R} (hdiv : ∀ i j, d ∣ D i j)
    (data : SmithNormalFormData D) :
    SmithNormalFormData
      (fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 D :
        Matrix (Unit ⊕ m) (Unit ⊕ n) R) where
  r := Option data.r
  fintype_r := @instFintypeOption data.r data.fintype_r
  order := @SmithNormalFormData.consOrder data.r data.fintype_r data.order
  row := fun k =>
    match k with
    | none => Sum.inl ()
    | some k => Sum.inr (data.row k)
  col := fun k =>
    match k with
    | none => Sum.inl ()
    | some k => Sum.inr (data.col k)
  diag := fun k => k.elim d data.diag
  row_injective := by
    intro a b h
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · simp only at h
      exact congrArg some (data.row_injective (Sum.inr.inj h))
  col_injective := by
    intro a b h
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · simp only at h
      exact congrArg some (data.col_injective (Sum.inr.inj h))
  entry_diag := by
    intro k
    cases k with
    | none => simp
    | some k => simpa using data.entry_diag k
  entry_zero := by
    intro i j h
    cases i with
    | inl iu =>
        cases j with
        | inl ju =>
            exfalso
            exact (h none).elim (by simp) (by simp)
        | inr jn => simp
    | inr im =>
        cases j with
        | inl ju => simp
        | inr jn =>
            apply data.entry_zero
            intro k
            specialize h (some k)
            rcases h with hrow | hcol
            · exact Or.inl (fun hk => hrow (by simp [hk]))
            · exact Or.inr (fun hk => hcol (by simp [hk]))
  divides_chain := by
    have hhead (k : data.r) : d ∣ data.diag k := by
      rw [← data.entry_diag k]
      exact hdiv (data.row k) (data.col k)
    intro k hnext
    exact @consOrder_divides_chain R _ data.r data.fintype_r d data.order data.diag hhead
      data.divides_chain k hnext

/-- Prepending a pivot that divides every tail entry preserves Smith normal form. -/
lemma isSmithNormalForm_blockDiag
    (d : R) {D : Matrix m n R} (hdiv : ∀ i j, d ∣ D i j)
    (hD : IsSmithNormalForm D) :
    IsSmithNormalForm
      (fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 D :
        Matrix (Unit ⊕ m) (Unit ⊕ n) R) := by
  rcases hD with ⟨data⟩
  exact ⟨smithNormalFormData_blockDiag d hdiv data⟩

/-- Lift a tail Smith witness through a block diagonal head pivot. -/
theorem smith_blockDiag_pivot
    (d : R) {A : Matrix m n R} (hdivA : ∀ i j, d ∣ A i j)
    (hA : HasSmithNormalForm A) :
    HasSmithNormalForm
      (fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 A :
        Matrix (Unit ⊕ m) (Unit ⊕ n) R) := by
  rcases hA with ⟨P, Q, D, hP, hQ, hD, hEq⟩
  let Pblk : Matrix (Unit ⊕ m) (Unit ⊕ m) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 P
  let Qblk : Matrix (Unit ⊕ n) (Unit ⊕ n) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 Q
  let Dblk : Matrix (Unit ⊕ m) (Unit ⊕ n) R :=
    fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 D
  have hdivD : ∀ i j, d ∣ D i j := by
    rw [hEq]
    exact Matrix.dvd_mul_right_of_dvd_entries d Q (Matrix.dvd_mul_left_of_dvd_entries d P hdivA)
  refine ⟨Pblk, Qblk, Dblk, ?_, ?_, ?_, ?_⟩
  · exact gaussInvertibleMatrix_blockDiag_one hP
  · exact gaussInvertibleMatrix_blockDiag_one hQ
  · exact isSmithNormalForm_blockDiag d hdivD hD
  · calc
      Dblk = fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 (P * A * Q) := by
        simp [Dblk, hEq]
      _ = Pblk *
            (fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 A :
              Matrix (Unit ⊕ m) (Unit ⊕ n) R) * Qblk := by
        simp [Pblk, Qblk, fromBlocks_multiply, Matrix.mul_assoc]

/-- Lift from an isolated-pivot Smith-ready matrix in head-tail coordinates. -/
theorem smith_of_blockReady_reindex
    (A : Matrix (Unit ⊕ m) (Unit ⊕ n) R)
    (d : R)
    (h₁₁ : A.toBlocks₁₁ = fun _ _ : Unit => d)
    (h₁₂ : A.toBlocks₁₂ = 0) (h₂₁ : A.toBlocks₂₁ = 0)
    (hdiv : ∀ i j, d ∣ A.toBlocks₂₂ i j)
    (hTail : HasSmithNormalForm A.toBlocks₂₂) :
    HasSmithNormalForm A := by
  have hA :
      A =
        fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 A.toBlocks₂₂ := by
    exact (Matrix.ext_iff_blocks).2 ⟨h₁₁, h₁₂, h₂₁, rfl⟩
  rw [hA]
  exact smith_blockDiag_pivot d hdiv hTail

section AppendZeroCols

variable {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- Smith-normal-form data remains valid after appending zero columns. -/
noncomputable def smithNormalFormData_appendZeroCols
    {D : Matrix m n R} (data : SmithNormalFormData D) :
    SmithNormalFormData (Matrix.appendZeroCols (κ := κ) D) where
  r := data.r
  fintype_r := data.fintype_r
  order := data.order
  row := data.row
  col := fun k => Sum.inl (data.col k)
  diag := data.diag
  row_injective := data.row_injective
  col_injective := by
    intro a b h
    exact data.col_injective (Sum.inl.inj h)
  entry_diag := by
    intro k
    exact data.entry_diag k
  entry_zero := by
    intro i j h
    cases j with
    | inl jn =>
        apply data.entry_zero
        intro k
        specialize h k
        rcases h with hrow | hcol
        · exact Or.inl hrow
        · exact Or.inr (fun hk => hcol (by simp [hk]))
    | inr jk =>
        rfl
  divides_chain := data.divides_chain

/-- Appending zero columns preserves Smith normal form. -/
lemma isSmithNormalForm_appendZeroCols
    {D : Matrix m n R} (hD : IsSmithNormalForm D) :
    IsSmithNormalForm (Matrix.appendZeroCols (κ := κ) D) := by
  rcases hD with ⟨data⟩
  exact ⟨smithNormalFormData_appendZeroCols (κ := κ) data⟩

/-- Zero-column padding preserves attainability of Smith normal form. -/
theorem hasSmithNormalForm_appendZeroCols
    {A : Matrix m n R} (hA : HasSmithNormalForm A) :
    HasSmithNormalForm (Matrix.appendZeroCols (κ := κ) A) := by
  rcases hA with ⟨P, Q, D, hP, hQ, hD, hEq⟩
  let Qblk : Matrix (n ⊕ κ) (n ⊕ κ) R :=
    fromBlocks Q 0 0 (1 : Matrix κ κ R)
  refine ⟨P, Qblk, Matrix.appendZeroCols (κ := κ) D, hP,
    gaussInvertibleMatrix_blockDiag_right_one (κ := κ) hQ,
    isSmithNormalForm_appendZeroCols (κ := κ) hD, ?_⟩
  calc
    Matrix.appendZeroCols (κ := κ) D =
        Matrix.appendZeroCols (κ := κ) (P * A * Q) := by
      rw [hEq]
    _ = Matrix.appendZeroCols (κ := κ) (P * (A * Q)) := by
      rw [Matrix.mul_assoc]
    _ = P * Matrix.appendZeroCols (κ := κ) (A * Q) := by
      rw [Matrix.mul_appendZeroCols]
    _ = P * (Matrix.appendZeroCols (κ := κ) A * Qblk) := by
      rw [Matrix.appendZeroCols_mul_blockDiag_right]
    _ = P * Matrix.appendZeroCols (κ := κ) A * Qblk := by
      rw [Matrix.mul_assoc]

end AppendZeroCols

end BlockLift

end MatDecompFormal.Instances
