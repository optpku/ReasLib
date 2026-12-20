/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Set.TwoPiece
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-piece witnesses for failure of Carathéodory measurability

A set `E` fails the Carathéodory criterion for an outer measure exactly
when some test set `T` has strictly smaller outer measure than the sum
of the outer measures of `T ∩ E` and `T \ E`. These two disjoint pieces
give a finite witness to failure of additivity. Adding empty sets gives
a countable witness with the same union and sum.

## References

* Terence Tao, *Analysis II* (2022), Chapter 7.
-/

public section

open scoped BigOperators

/-- The outer-measure sum of the two-piece family is the two-term sum. -/
lemma MeasureTheory.OuterMeasure.tsum_twoPieceFamily
    {α : Type*} (m : MeasureTheory.OuterMeasure α)
    (E T : Set α) :
    (∑' n : ℕ, m (Set.twoPieceFamily E T n)) =
      m (T ∩ E) + m (T \ E) := by
  have htsum :
      (∑' n : ℕ, m (Set.twoPieceFamily E T n)) =
        (∑ n ∈ ({0, 1} : Finset ℕ), m (Set.twoPieceFamily E T n)) := by
    refine tsum_eq_sum ?_
    intro n hn
    have hne0 : n ≠ 0 := by
      intro h
      apply hn
      simp [h]
    have hne1 : n ≠ 1 := by
      intro h
      apply hn
      simp [h]
    simp [Set.twoPieceFamily, hne0, hne1]
  rw [htsum]
  simp [Set.twoPieceFamily]

/-- Strict two-piece inequality implies failure of countable
additivity for the associated countable family. -/
lemma MeasureTheory.OuterMeasure.iUnion_twoPieceFamily_ne_tsum
    {α : Type*} (m : MeasureTheory.OuterMeasure α)
    (E T : Set α) (hStrict : m T < m (T ∩ E) + m (T \ E)) :
    m (⋃ n : ℕ, Set.twoPieceFamily E T n) ≠
      ∑' n : ℕ, m (Set.twoPieceFamily E T n) := by
  intro hEq
  have hUnion : (⋃ n : ℕ, Set.twoPieceFamily E T n) = T :=
    (Set.twoPieceFamily_properties E T).2
  have hTsum :
      (∑' n : ℕ, m (Set.twoPieceFamily E T n)) =
        m (T ∩ E) + m (T \ E) :=
    MeasureTheory.OuterMeasure.tsum_twoPieceFamily m E T
  have hEq' : m T = m (T ∩ E) + m (T \ E) := by
    calc
      m T = m (⋃ n : ℕ, Set.twoPieceFamily E T n) := by
        simpa [hUnion]
      _ = ∑' n : ℕ, m (Set.twoPieceFamily E T n) := hEq
      _ = m (T ∩ E) + m (T \ E) := hTsum
  exact (ne_of_lt hStrict) hEq'

/-- Any strict split witness for the given outer measure directly
yields a countable pairwise-disjoint family on which outer measure fails countable additivity. -/
lemma MeasureTheory.OuterMeasure.exists_disjoint_family_of_exists_strict_split
    {α : Type*} (m : MeasureTheory.OuterMeasure α) (hExists :
      ∃ E T : Set α,
        m T <
          m (T ∩ E) +
            m (T \ E)) :
    ∃ A : ℕ → Set α,
      Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) ∧
        m (⋃ j : ℕ, A j) ≠
          ∑' j : ℕ, m (A j) := by
  rcases hExists with ⟨E, T, hStrict⟩
  refine ⟨Set.twoPieceFamily E T, ?_, ?_⟩
  · exact (Set.twoPieceFamily_properties E T).1
  · exact
      MeasureTheory.OuterMeasure.iUnion_twoPieceFamily_ne_tsum
        m E T hStrict

/-- If `E` fails Carathéodory measurability for `m`, some test set `T` has
outer measure strictly below the sum of the outer measures of its two pieces. -/
theorem MeasureTheory.OuterMeasure.exists_strict_split_of_not_isCaratheodory
    {α : Type*} {m : MeasureTheory.OuterMeasure α} {E : Set α}
    (hE : ¬ m.IsCaratheodory E) :
    ∃ T : Set α, m T < m (T ∩ E) + m (T \ E) := by
  have hnot : ¬ ∀ T : Set α, m (T ∩ E) + m (T \ E) ≤ m T :=
    (not_congr (m.isCaratheodory_iff_le' (s := E))).1 hE
  obtain ⟨T, hT⟩ := not_forall.mp hnot
  exact ⟨T, lt_of_not_ge hT⟩

/-- A strict split of a test set `T` into `T ∩ E` and `T \ E` certifies failure of
Carathéodory measurability of `E` for `m`. -/
theorem MeasureTheory.OuterMeasure.not_isCaratheodory_of_strict_split
    {α : Type*} {m : MeasureTheory.OuterMeasure α} {E T : Set α}
    (hStrict : m T < m (T ∩ E) + m (T \ E)) :
    ¬ m.IsCaratheodory E := by
  intro hE
  exact (not_le_of_gt hStrict) ((m.isCaratheodory_iff_le' (s := E)).1 hE T)

/-- Failure of Carathéodory measurability for `E` is equivalent to the existence
of a test set `T` with a strict outer-measure split by `E`. -/
theorem MeasureTheory.OuterMeasure.not_isCaratheodory_iff_exists_strict_split
    {α : Type*} {m : MeasureTheory.OuterMeasure α} {E : Set α} :
    (¬ m.IsCaratheodory E) ↔ ∃ T : Set α, m T < m (T ∩ E) + m (T \ E) := by
  constructor
  · exact MeasureTheory.OuterMeasure.exists_strict_split_of_not_isCaratheodory
  · rintro ⟨T, hT⟩
    exact MeasureTheory.OuterMeasure.not_isCaratheodory_of_strict_split hT

/-- The union of the finite partition of `T` has outer measure `m T`, and
the sum over its two pieces is `m (T ∩ E) + m (T \ E)`. -/
theorem MeasureTheory.OuterMeasure.iUnion_and_sum_twoPieceFamilyFin
    {α : Type*} (m : MeasureTheory.OuterMeasure α) (E T : Set α) :
    m (⋃ j : Fin 2, Set.twoPieceFamilyFin E T j) = m T ∧
      (∑ j : Fin 2, m (Set.twoPieceFamilyFin E T j)) = m (T ∩ E) + m (T \ E) := by
  constructor
  · have hUnion : (⋃ j : Fin 2, Set.twoPieceFamilyFin E T j) = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        unfold Set.twoPieceFamilyFin at hj
        split at hj <;> exact hj.1
      · intro hx
        by_cases hxE : x ∈ E
        · exact Set.mem_iUnion.mpr ⟨0, show x ∈ T ∩ E from ⟨hx, hxE⟩⟩
        · exact Set.mem_iUnion.mpr ⟨1, show x ∈ T \ E from ⟨hx, hxE⟩⟩
    rw [hUnion]
  · exact Fin.sum_univ_two (fun j => m (Set.twoPieceFamilyFin E T j))

/-- A strict split inequality for `T` and `E` gives failure of finite additivity
on the corresponding two-piece partition. -/
theorem MeasureTheory.OuterMeasure.iUnion_twoPieceFamilyFin_ne_sum
    {α : Type*} (m : MeasureTheory.OuterMeasure α) (E T : Set α)
    (hStrict : m T < m (T ∩ E) + m (T \ E)) :
    m (⋃ j : Fin 2, Set.twoPieceFamilyFin E T j) ≠
      ∑ j : Fin 2, m (Set.twoPieceFamilyFin E T j) := by
  obtain ⟨hUnion, hSum⟩ := m.iUnion_and_sum_twoPieceFamilyFin E T
  rw [hUnion, hSum]
  exact ne_of_lt hStrict
