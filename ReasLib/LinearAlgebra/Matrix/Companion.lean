/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Companion matrices

The standard companion matrix is defined entrywise for every polynomial over a
field. This file relates it to multiplication in the standard power basis of
an adjoined root and gives characteristic-polynomial and reindexing laws.
-/

@[expose] public section

universe u v w

namespace MatDecompFormal.Instances

open Matrix
open scoped Polynomial

variable {K : Type w} {ι : Type u}

/--
Standard companion matrix for any polynomial over a field, indexed by
`Fin p.natDegree`.

With this convention, the matrix sends the cyclic basis vector `e_j` to
`e_{j+1}` for `j + 1 < p.natDegree`; the last column records the negative lower
coefficients of `p`.
-/
def companionMatrixFin [Field K] (p : K[X]) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) K :=
  fun i j =>
    if (j : Nat) + 1 = i then
      1
    else if (j : Nat) = p.natDegree - 1 then
      -p.coeff i
    else
      0

/--
Entrywise statement that `C` is the companion matrix of `p`, up to a reindexing
of the matrix indices by `Fin p.natDegree`.
-/
def IsCompanionMatrix
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (C : Matrix ι ι K) (p : K[X]) : Prop :=
  ∃ e : ι ≃ Fin p.natDegree,
    Matrix.reindex e e C = companionMatrixFin p

/--
`C` is a single companion block for the monic positive-degree polynomial `p`
when its index has cardinality `p.natDegree` and it is the companion matrix
of `p` up to reindexing.
-/
def SingleCompanionBlockForm
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (C : Matrix ι ι K) (p : K[X]) : Prop :=
  p.Monic ∧ 0 < p.natDegree ∧ p.natDegree = Fintype.card ι ∧
    IsCompanionMatrix C p

/-- The dimension of a single companion block for `p` is the degree of `p`. -/
theorem singleCompanionBlockForm_card_eq_natDegree
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} {p : K[X]}
    (h : SingleCompanionBlockForm C p) :
    Fintype.card ι = p.natDegree :=
  h.2.2.1.symm

/-- The standard companion matrix is a companion matrix for its polynomial. -/
theorem isCompanionMatrix_companionMatrixFin
    [Field K] (p : K[X]) :
    IsCompanionMatrix (K := K) (ι := Fin p.natDegree)
      (companionMatrixFin p) p := by
  refine ⟨Equiv.refl _, ?_⟩
  ext i j
  simp [Matrix.reindex_apply]

/--
The standard companion matrix gives a verified single companion block whenever
the polynomial is monic and has positive degree.
-/
theorem singleCompanionBlockForm_companionMatrixFin
    [Field K] (p : K[X]) (hmonic : p.Monic) (hpos : 0 < p.natDegree) :
    SingleCompanionBlockForm (K := K) (ι := Fin p.natDegree)
      (companionMatrixFin p) p := by
  refine ⟨hmonic, hpos, ?_, isCompanionMatrix_companionMatrixFin p⟩
  simp

/-- For monic `p`, the companion matrix is root multiplication in the standard
power basis of `AdjoinRoot p`. -/
theorem companionMatrixFin_eq_adjoinRoot_leftMulMatrix_powerBasis
    {K : Type u} [Field K] {p : K[X]} (hp_monic : p.Monic) :
    companionMatrixFin p =
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hp_monic).basis)
        (AdjoinRoot.powerBasis' hp_monic).gen := by
  ext i j
  have hminpolyGen : (AdjoinRoot.powerBasis' hp_monic).minpolyGen = p := by
    rw [PowerBasis.minpolyGen_eq]
    rw [AdjoinRoot.powerBasis'_gen]
    simpa [hp_monic.leadingCoeff] using (AdjoinRoot.minpoly_root hp_monic.ne_zero)
  rw [PowerBasis.leftMulMatrix]
  change
    companionMatrixFin p i j =
      (if (j : Nat) + 1 = (AdjoinRoot.powerBasis' hp_monic).dim then
        -((AdjoinRoot.powerBasis' hp_monic).minpolyGen).coeff (i : Nat)
      else if (i : Nat) = (j : Nat) + 1 then 1 else 0)
  simp only [hminpolyGen, AdjoinRoot.powerBasis'_dim]
  by_cases hlast : (j : Nat) + 1 = p.natDegree
  · have hnot_shift : ¬(j : Nat) + 1 = (i : Nat) := by
      intro hji
      have hi_eq : (i : Nat) = p.natDegree := by omega
      exact Nat.ne_of_lt i.2 hi_eq
    unfold companionMatrixFin
    rw [ite_eq_left hlast, ite_eq_right hnot_shift]
    have hjlast : (j : Nat) = p.natDegree - 1 := by omega
    rw [ite_eq_left hjlast]
  · have hnot_last : ¬(j : Nat) = p.natDegree - 1 := by
      intro hj
      have : (j : Nat) + 1 = p.natDegree := by omega
      exact hlast this
    by_cases hshift : (i : Nat) = (j : Nat) + 1
    · have hshift' : (j : Nat) + 1 = (i : Nat) := by omega
      unfold companionMatrixFin
      rw [ite_eq_right hlast, ite_eq_left hshift', ite_eq_left hshift]
    · have hshift' : ¬(j : Nat) + 1 = (i : Nat) := by omega
      unfold companionMatrixFin
      rw [ite_eq_right hlast, ite_eq_right hshift', ite_eq_right hnot_last, ite_eq_right hshift]

/--
For a monic polynomial, multiplication by the adjoined root in the standard
power basis is the companion matrix of that polynomial up to reindexing.
-/
theorem isCompanionMatrix_adjoinRoot_leftMulMatrix_powerBasis
    [Field K] (p : K[X]) (hmonic : p.Monic) :
    IsCompanionMatrix (K := K) (ι := Fin p.natDegree)
      ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis)
        (AdjoinRoot.powerBasis' hmonic).gen) p := by
  refine ⟨Equiv.refl _, ?_⟩
  exact (companionMatrixFin_eq_adjoinRoot_leftMulMatrix_powerBasis hmonic).symm

/--
The standard power basis of `AdjoinRoot p` supplies a verified single companion
block for every monic positive-degree polynomial `p`.
-/
theorem singleCompanionBlockForm_adjoinRoot_leftMulMatrix_powerBasis
    [Field K] (p : K[X]) (hmonic : p.Monic) (hpos : 0 < p.natDegree) :
    SingleCompanionBlockForm (K := K) (ι := Fin p.natDegree)
      ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis)
        (AdjoinRoot.powerBasis' hmonic).gen) p := by
  refine ⟨hmonic, hpos, ?_, ?_⟩
  · simp
  · exact isCompanionMatrix_adjoinRoot_leftMulMatrix_powerBasis p hmonic

/--
For a monic positive-degree polynomial, reindexing the standard power-basis
matrix of multiplication by the adjoined root along `Equiv.ulift.symm` gives a
single companion block on the lifted index type.
-/
theorem singleCompanionBlockForm_adjoinRoot_leftMulMatrix_powerBasis_ulift
    [Field K] (p : K[X]) (hmonic : p.Monic) (hpos : 0 < p.natDegree) :
    SingleCompanionBlockForm (K := K) (ι := ULift.{u, 0} (Fin p.natDegree))
      (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm
        ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis)
          (AdjoinRoot.powerBasis' hmonic).gen)) p := by
  have hfin : SingleCompanionBlockForm (K := K) (ι := Fin p.natDegree)
      ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis)
        (AdjoinRoot.powerBasis' hmonic).gen) p :=
    singleCompanionBlockForm_adjoinRoot_leftMulMatrix_powerBasis p hmonic hpos
  rcases hfin with ⟨hp, hdeg, hcard, hcomp⟩
  refine ⟨hp, hdeg, ?_, ?_⟩
  · simp
  · rcases hcomp with ⟨e, he⟩
    refine ⟨Equiv.ulift.trans e, ?_⟩
    exact he

/-- The standard companion matrix of a monic polynomial `p` has characteristic polynomial `p`. -/
theorem companionMatrixFin_charpoly
    [Field K] {p : K[X]} (hmonic : p.Monic) :
    (companionMatrixFin p).charpoly = p := by
  classical
  let pb := AdjoinRoot.powerBasis' hmonic
  let L : Matrix (Fin p.natDegree) (Fin p.natDegree) K :=
    (Algebra.leftMulMatrix pb.basis) pb.gen
  have hIsComp :
      IsCompanionMatrix (K := K) (ι := Fin p.natDegree) L p := by
    simpa [L, pb] using
      isCompanionMatrix_adjoinRoot_leftMulMatrix_powerBasis (K := K) p hmonic
  let e := Classical.choose hIsComp
  have he : Matrix.reindex e e L = companionMatrixFin p :=
    Classical.choose_spec hIsComp
  have hcharComp : (companionMatrixFin p).charpoly = L.charpoly := by
    have hcharReindex : (Matrix.reindex e e L).charpoly = L.charpoly :=
      Matrix.charpoly_reindex e L
    rwa [he] at hcharReindex
  have hcharLeft : L.charpoly = minpoly K pb.gen := by
    exact charpoly_leftMulMatrix (R := K) pb
  have hmin : minpoly K pb.gen = p := by
    have hminpolyGen : pb.minpolyGen = p := by
      rw [PowerBasis.minpolyGen_eq]
      rw [AdjoinRoot.powerBasis'_gen]
      simpa [hmonic.leadingCoeff] using
        (AdjoinRoot.minpoly_root hmonic.ne_zero)
    simpa [pb] using hminpolyGen
  exact hcharComp.trans (hcharLeft.trans hmin)

/-- A verified single companion block has characteristic polynomial `p`. -/
theorem singleCompanionBlockForm_charpoly
    [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} {p : K[X]}
    (h : SingleCompanionBlockForm C p) :
    C.charpoly = p := by
  classical
  rcases h.2.2.2 with ⟨e, he⟩
  have hcharReindex : (Matrix.reindex e e C).charpoly = C.charpoly :=
    Matrix.charpoly_reindex e C
  rw [he] at hcharReindex
  exact hcharReindex.symm.trans (companionMatrixFin_charpoly (K := K) h.1)

/-- Single companion-block form is invariant under index reindexing. -/
theorem singleCompanionBlockForm_reindex
    [Field K]
    {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (e : ι ≃ κ) {C : Matrix ι ι K} {p : K[X]}
    (h : SingleCompanionBlockForm C p) :
    SingleCompanionBlockForm (Matrix.reindex e e C) p := by
  rcases h with ⟨hmonic, hpos, hcard, hcomp⟩
  refine ⟨hmonic, hpos, ?_, ?_⟩
  · simpa [Fintype.card_congr e] using hcard
  · rcases hcomp with ⟨toFin, htoFin⟩
    refine ⟨e.symm.trans toFin, ?_⟩
    ext i j
    simpa [Matrix.reindex_apply] using congrFun (congrFun htoFin i) j

/--
Every one-dimensional block is the companion matrix of the linear polynomial
`X - a`, where `a` is its unique entry.
-/
theorem isCompanionMatrix_unit_X_sub_C
    [Field K] (C : Matrix Unit Unit K) :
    IsCompanionMatrix C (Polynomial.X - Polynomial.C (C () ())) := by
  let p : K[X] := Polynomial.X - Polynomial.C (C () ())
  have hdeg : p.natDegree = 1 := by
    simp [p]
  have hpos : 0 < p.natDegree := by
    rw [hdeg]
    decide
  let e : Unit ≃ Fin p.natDegree := {
    toFun := fun _ => ⟨0, hpos⟩
    invFun := fun _ => ()
    left_inv := by
      intro x
      cases x
      rfl
    right_inv := by
      intro x
      apply Fin.ext
      have hx : x.1 < 1 := by
        simpa [hdeg] using x.2
      omega
  }
  refine ⟨e, ?_⟩
  ext i j
  have hi0 : (i : Nat) = 0 := by
    have hx : i.1 < 1 := by
      simpa [hdeg] using i.2
    omega
  have hj0 : (j : Nat) = 0 := by
    have hx : j.1 < 1 := by
      simpa [hdeg] using j.2
    omega
  simp [e, companionMatrixFin, p, hdeg, hi0, hj0]

/--
Every one-dimensional matrix is a single companion block for `X - C a`,
where `a` is its unique entry.
-/
theorem singleCompanionBlockForm_unit_X_sub_C
    [Field K] (C : Matrix Unit Unit K) :
    SingleCompanionBlockForm C (Polynomial.X - Polynomial.C (C () ())) := by
  let p : K[X] := Polynomial.X - Polynomial.C (C () ())
  have hdeg : p.natDegree = 1 := by
    simp [p]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [p] using Polynomial.monic_X_sub_C (C () ())
  · rw [hdeg]
    decide
  · simp
  · simpa [p] using isCompanionMatrix_unit_X_sub_C C

end MatDecompFormal.Instances
