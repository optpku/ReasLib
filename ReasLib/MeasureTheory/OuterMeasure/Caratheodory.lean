/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum

/-!
# Additivity and approximation for Carathéodory sets

Intersecting an arbitrary set with a finite disjoint union of Carathéodory
measurable sets splits its outer measure into a finite sum. The induced
measure is countably additive on disjoint families of Carathéodory sets.

Disjoint cover and finite approximation estimates pass from a generated
σ-algebra to the Carathéodory σ-algebra when every Carathéodory set lies
between two sets in the generated σ-algebra whose difference is null.
The upper set preserves the excess-mass estimate for covers, and the lower
set preserves the symmetric-difference estimate for finite approximations.

## References

* Terence Tao, *Analysis II* (2022), Chapter 7.
* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 1.
-/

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

open Set
open scoped ENNReal symmDiff

universe u

/-- Suppose the sets measurable in the σ-algebra generated by `𝒜` admit countable disjoint
covers by members of `𝒜` with arbitrarily small excess outer measure, and those of finite
outer measure admit finite disjoint approximations with arbitrarily small symmetric-difference
outer measure. Both conclusions extend to the Carathéodory measurable sets for `μ` if each
such set lies between two sets measurable in the generated σ-algebra whose difference is
`μ`-null. The upper hull transfers the cover estimate and the lower hull transfers the
finite approximation estimate. -/
public theorem approximation_of_nullSandwich {Ω : Type u}
    (μ : OuterMeasure Ω) (𝒜 : Set (Set Ω))
    (hcover :
      ∀ A : Set Ω, MeasurableSet[MeasurableSpace.generateFrom 𝒜] A →
        ∀ ε : ℝ, 0 < ε →
          ∃ s : ℕ → Set Ω,
            (∀ n, s n ∈ 𝒜) ∧
            Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧
            A ⊆ ⋃ n, s n ∧
            μ ((⋃ n, s n) \ A) < ENNReal.ofReal ε)
    (hfin :
      ∀ A : Set Ω, MeasurableSet[MeasurableSpace.generateFrom 𝒜] A → μ A < ∞ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (n : ℕ) (s : Fin n → Set Ω),
            (∀ i, s i ∈ 𝒜) ∧
            Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧
            μ (A ∆ ⋃ i, s i) < ENNReal.ofReal ε)
    (hsandwich :
      ∀ A : Set Ω, MeasurableSet[μ.caratheodory] A →
        ∃ Aminus Aplus : Set Ω,
          MeasurableSet[MeasurableSpace.generateFrom 𝒜] Aminus ∧
          MeasurableSet[MeasurableSpace.generateFrom 𝒜] Aplus ∧
          Aminus ⊆ A ∧
          A ⊆ Aplus ∧
          μ (Aplus \ Aminus) = 0) :
    (∀ A : Set Ω, MeasurableSet[μ.caratheodory] A →
      ∀ ε : ℝ, 0 < ε →
        ∃ s : ℕ → Set Ω,
          (∀ n, s n ∈ 𝒜) ∧
          Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧
          A ⊆ ⋃ n, s n ∧
          μ ((⋃ n, s n) \ A) < ENNReal.ofReal ε) ∧
      (∀ A : Set Ω, MeasurableSet[μ.caratheodory] A → μ A < ∞ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (n : ℕ) (s : Fin n → Set Ω),
            (∀ i, s i ∈ 𝒜) ∧
            Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧
            μ (A ∆ ⋃ i, s i) < ENNReal.ofReal ε) := by
  constructor
  · intro A hA ε hε
    rcases hsandwich A hA with ⟨Aminus, Aplus, hAminus, hAplus, hAminusA, hAAplus, hgap⟩
    rcases hcover Aplus hAplus ε hε with ⟨s, hs_mem, hs_disjoint, hAplus_subset, hs_diff_lt⟩
    refine ⟨s, hs_mem, hs_disjoint, hAAplus.trans hAplus_subset, ?_⟩
    have hAplus_diff_zero : μ (Aplus \ A) = 0 := by
      refine measure_mono_null ?_ hgap
      intro x hx
      exact ⟨hx.1, fun hxAminus ↦ hx.2 (hAminusA hxAminus)⟩
    have hsubset :
        (⋃ n, s n) \ A ⊆ ((⋃ n, s n) \ Aplus) ∪ (Aplus \ A) := by
      intro x hx
      by_cases hxAplus : x ∈ Aplus
      · exact Or.inr ⟨hxAplus, hx.2⟩
      · exact Or.inl ⟨hx.1, hxAplus⟩
    calc
      μ ((⋃ n, s n) \ A) ≤ μ (((⋃ n, s n) \ Aplus) ∪ (Aplus \ A)) := measure_mono hsubset
      _ ≤ μ ((⋃ n, s n) \ Aplus) + μ (Aplus \ A) := measure_union_le _ _
      _ = μ ((⋃ n, s n) \ Aplus) := by rw [hAplus_diff_zero, add_zero]
      _ < ENNReal.ofReal ε := hs_diff_lt
  · intro A hA hμA ε hε
    rcases hsandwich A hA with ⟨Aminus, Aplus, hAminus, hAplus, hAminusA, hAAplus, hgap⟩
    have hAminus_finite : μ Aminus < ∞ := lt_of_le_of_lt (measure_mono hAminusA) hμA
    rcases hfin Aminus hAminus hAminus_finite ε hε with ⟨n, s, hs_mem, hs_disjoint, hs_diff_lt⟩
    refine ⟨n, s, hs_mem, hs_disjoint, ?_⟩
    have hA_diff_zero : μ (A \ Aminus) = 0 := by
      refine measure_mono_null ?_ hgap
      intro x hx
      exact ⟨hAAplus hx.1, hx.2⟩
    have hsubset :
        A ∆ ⋃ i, s i ⊆ (A \ Aminus) ∪ (Aminus ∆ ⋃ i, s i) := by
      intro x hx
      rcases hx with hx | hx
      · by_cases hxAminus : x ∈ Aminus
        · exact Or.inr (Or.inl ⟨hxAminus, hx.2⟩)
        · exact Or.inl ⟨hx.1, hxAminus⟩
      · exact Or.inr (Or.inr ⟨hx.1, fun hxAminus ↦ hx.2 (hAminusA hxAminus)⟩)
    calc
      μ (A ∆ ⋃ i, s i) ≤ μ ((A \ Aminus) ∪ (Aminus ∆ ⋃ i, s i)) := measure_mono hsubset
      _ ≤ μ (A \ Aminus) + μ (Aminus ∆ ⋃ i, s i) := measure_union_le _ _
      _ = μ (Aminus ∆ ⋃ i, s i) := by rw [hA_diff_zero, zero_add]
      _ < ENNReal.ofReal ε := hs_diff_lt

end MeasureTheory.OuterMeasure
