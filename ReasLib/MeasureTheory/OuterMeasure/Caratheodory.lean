/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpace

namespace MeasureTheory.OuterMeasure

/-- A member of a pairwise disjoint family is disjoint from the union over a finite set of other
indices. -/
private lemma disjoint_biUnion_finset_of_not_mem {α J : Type*}
    (E : J → Set α) (hDisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (s : Finset J) (i : J) (hi : i ∉ s) :
    Disjoint (E i) (⋃ j ∈ (s : Set J), E j) := by
  rw [Set.disjoint_iUnion_right]
  intro j
  rw [Set.disjoint_iUnion_right]
  intro hj
  have hij : i ≠ j := by
    intro hEq
    apply hi
    simpa [hEq] using hj
  exact hDisj hij

/-- An outer measure of the intersection of an arbitrary set with a finite union of pairwise disjoint
Carathéodory sets equals the sum of the corresponding intersection outer measures. -/
public lemma measure_inter_biUnion_finset {α J : Type*}
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α)
    (s : Finset J) :
    mStar (A ∩ ⋃ j ∈ (s : Set J), E j) = Finset.sum s (fun j => mStar (A ∩ E j)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert i s hi hs =>
      have hDisjUnion : Disjoint (E i) (⋃ j ∈ (s : Set J), E j) :=
        disjoint_biUnion_finset_of_not_mem E hDisj s i hi
      have hSplit :
          mStar (A ∩ (E i ∪ ⋃ j ∈ (s : Set J), E j)) =
            mStar (A ∩ E i) + mStar (A ∩ ⋃ j ∈ (s : Set J), E j) := by
        exact mStar.measure_inter_union hDisjUnion.le_bot (hMeas i)
      calc
        mStar (A ∩ ⋃ j ∈ ((insert i s : Finset J) : Set J), E j)
            = mStar (A ∩ (E i ∪ ⋃ j ∈ (s : Set J), E j)) := by
              simp
        _ = mStar (A ∩ E i) + mStar (A ∩ ⋃ j ∈ (s : Set J), E j) := hSplit
        _ = mStar (A ∩ E i) + Finset.sum s (fun j => mStar (A ∩ E j)) := by
              rw [hs]
        _ = Finset.sum (insert i s) (fun j => mStar (A ∩ E j)) := by
              simp [hi]

/-- The induced Carathéodory measure of a finite disjoint union is the sum of the measures. -/
private lemma toMeasure_iUnion_fintype_eq_sum {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
      ∑ j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j) := by
  classical
  let μ : @MeasureTheory.Measure α mStar.caratheodory := (mStar.toMeasure (ms := mStar.caratheodory) le_rfl)
  have hPairwiseDisjoint : Set.PairwiseDisjoint ((Finset.univ : Finset J) : Set J) E := by
    intro i hi j hj hij
    exact hDisj hij
  have hMeasFinite : ∀ j ∈ (Finset.univ : Finset J), @MeasurableSet α mStar.caratheodory (E j) := by
    intro j hj
    exact hMeas j
  have hBiUnion :
      μ (⋃ j ∈ (Finset.univ : Finset J), E j) =
        ∑ p ∈ (Finset.univ : Finset J), μ (E p) := by
    exact MeasureTheory.measure_biUnion_finset (μ := μ) hPairwiseDisjoint hMeasFinite
  have hUnionEq : (⋃ j ∈ (Finset.univ : Finset J), E j) = ⋃ j, E j := by
    ext x
    simp
  calc
    (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j)
        = μ (⋃ j, E j) := by
          rfl
    _ = μ (⋃ j ∈ (Finset.univ : Finset J), E j) := by
          rw [hUnionEq]
    _ = ∑ p ∈ (Finset.univ : Finset J), μ (E p) := hBiUnion
    _ = ∑ j, μ (E j) := by
          simp
    _ = ∑ j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j) := by
          rfl

/-- For a finite pairwise disjoint family of Carathéodory sets, intersection outer measures and the
induced measure are finitely additive. -/
public theorem finite_additivity {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α) :
    mStar (A ∩ ⋃ j, E j) = ∑ j, mStar (A ∩ E j) ∧
      (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
        ∑ j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j) := by
  constructor
  · simpa using
      measure_inter_biUnion_finset
        mStar E hMeas hDisj A Finset.univ
  · exact toMeasure_iUnion_fintype_eq_sum mStar E hMeas hDisj

/-- A countable disjoint union of Carathéodory sets is Carathéodory measurable, and its
induced measure is the sum of the measures of its members. -/
public theorem countable_additivity {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    mStar.IsCaratheodory (⋃ j, E j) ∧
      (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
        ∑' j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j) := by
  have hMeasurable : ∀ j, MeasurableSet[mStar.caratheodory] (E j) := hMeas
  exact ⟨MeasurableSet.iUnion hMeasurable,
    MeasureTheory.measure_iUnion (μ := mStar.toMeasure (ms := mStar.caratheodory) le_rfl)
      hDisj hMeasurable⟩

end MeasureTheory.OuterMeasure
