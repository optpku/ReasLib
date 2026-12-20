/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.DynkinSystem
public import ReasLib.MeasureTheory.SetAlgebra
public import ReasLib.Data.Set.Trace
public import Mathlib.Tactic.FinCases

/-!
# A Dynkin system on four points

The empty set, the whole space, and four specified two-element subsets
of `Fin 4` form a Dynkin system. The family is closed under complements
and countable disjoint unions, but fails closure under arbitrary binary
unions, so it fails to be a set algebra.

Restricting the family to the three-point subset `{0, 1, 2}` gives a
trace that fails to be a Dynkin system. The example can be transported
to any universe.
-/

@[expose] public section

open Set MeasureTheory MeasurableSpace
open scoped MeasureTheory

universe u

/-- The six subsets of `Fin 4` consisting of the empty set, the whole space, and the four pairs `{0, 1}`, `{0, 3}`, `{1, 2}`, and `{2, 3}`. -/
def MeasurableSpace.DynkinSystem.fourPointFamily : Set (Set (Fin 4)) :=
  {∅, ({0, 1} : Set (Fin 4)), ({0, 3} : Set (Fin 4)), ({1, 2} : Set (Fin 4)),
    ({2, 3} : Set (Fin 4)), (univ : Set (Fin 4))}

/-- Membership in `MeasurableSpace.DynkinSystem.fourPointFamily` means being
one of its six explicit sets. -/
lemma MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff {s : Set (Fin 4)} :
    s ∈ MeasurableSpace.DynkinSystem.fourPointFamily ↔
      s = ∅ ∨
        s = ({0, 1} : Set (Fin 4)) ∨
          s = ({0, 3} : Set (Fin 4)) ∨
            s = ({1, 2} : Set (Fin 4)) ∨
              s = ({2, 3} : Set (Fin 4)) ∨
                s = (univ : Set (Fin 4)) := by
  simp [MeasurableSpace.DynkinSystem.fourPointFamily]

/-- Complements preserve the explicit six-set family on
`Fin 4`. -/
private lemma MeasurableSpace.DynkinSystem.fourPointFamily_compl_mem {s : Set (Fin 4)}
    (hs : s ∈ MeasurableSpace.DynkinSystem.fourPointFamily) : sᶜ ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
  -- Complements just permute the six listed sets.
  rcases MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff.mp hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [MeasurableSpace.DynkinSystem.fourPointFamily]
  · have hcomp : (({0, 1} : Set (Fin 4))ᶜ) = ({2, 3} : Set (Fin 4)) := by
      ext x
      fin_cases x <;> simp
    simp [hcomp, MeasurableSpace.DynkinSystem.fourPointFamily]
  · have hcomp : (({0, 3} : Set (Fin 4))ᶜ) = ({1, 2} : Set (Fin 4)) := by
      ext x
      fin_cases x <;> simp
    simp [hcomp, MeasurableSpace.DynkinSystem.fourPointFamily]
  · have hcomp : (({1, 2} : Set (Fin 4))ᶜ) = ({0, 3} : Set (Fin 4)) := by
      ext x
      fin_cases x <;> simp
    simp [hcomp, MeasurableSpace.DynkinSystem.fourPointFamily]
  · have hcomp : (({2, 3} : Set (Fin 4))ᶜ) = ({0, 1} : Set (Fin 4)) := by
      ext x
      fin_cases x <;> simp
    simp [hcomp, MeasurableSpace.DynkinSystem.fourPointFamily]
  · simp [MeasurableSpace.DynkinSystem.fourPointFamily]

/-- A nonempty proper member of the explicit six-set
family only admits `∅` or its complement as a disjoint partner in the family. -/
private lemma MeasurableSpace.DynkinSystem.fourPointFamily_eq_empty_or_compl_of_disjoint {s t : Set (Fin 4)}
    (hs : s ∈ MeasurableSpace.DynkinSystem.fourPointFamily) (ht : t ∈ MeasurableSpace.DynkinSystem.fourPointFamily) (hs_nonempty : s ≠ ∅)
    (hs_not_univ : s ≠ univ) (hdisj : Disjoint s t) :
    t = ∅ ∨ t = sᶜ := by
  classical
  rcases MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff.mp hs with hs' | hs' | hs' | hs' | hs' | hs'
  · exact (hs_nonempty hs').elim
  · subst hs'
    rcases MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff.mp ht with ht' | ht' | ht' | ht' | ht' | ht'
    · exact Or.inl ht'
    · subst ht'
      have hnot : ¬ Disjoint ({0, 1} : Set (Fin 4)) ({0, 1} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (0 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({0, 1} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (0 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({0, 1} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (1 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      right
      ext x
      fin_cases x <;> simp
    · subst ht'
      have hnot : ¬ Disjoint ({0, 1} : Set (Fin 4)) (univ : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (0 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
  · subst hs'
    rcases MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff.mp ht with ht' | ht' | ht' | ht' | ht' | ht'
    · exact Or.inl ht'
    · subst ht'
      have hnot : ¬ Disjoint ({0, 3} : Set (Fin 4)) ({0, 1} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (0 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({0, 3} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (0 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      right
      ext x
      fin_cases x <;> simp
    · subst ht'
      have hnot : ¬ Disjoint ({0, 3} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (3 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({0, 3} : Set (Fin 4)) (univ : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (0 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
  · subst hs'
    rcases MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff.mp ht with ht' | ht' | ht' | ht' | ht' | ht'
    · exact Or.inl ht'
    · subst ht'
      have hnot : ¬ Disjoint ({1, 2} : Set (Fin 4)) ({0, 1} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (1 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      right
      ext x
      fin_cases x <;> simp
    · subst ht'
      have hnot : ¬ Disjoint ({1, 2} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (1 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({1, 2} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (2 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({1, 2} : Set (Fin 4)) (univ : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (1 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
  · subst hs'
    rcases MeasurableSpace.DynkinSystem.mem_fourPointFamily_iff.mp ht with ht' | ht' | ht' | ht' | ht' | ht'
    · exact Or.inl ht'
    · subst ht'
      right
      ext x
      fin_cases x <;> simp
    · subst ht'
      have hnot : ¬ Disjoint ({2, 3} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (3 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({2, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (2 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({2, 3} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (2 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
    · subst ht'
      have hnot : ¬ Disjoint ({2, 3} : Set (Fin 4)) (univ : Set (Fin 4)) :=
        fun hd ↦ Set.disjoint_left.mp hd (show (2 : Fin 4) ∈ _ by simp) (by simp)
      exact (hnot hdisj).elim
  · exact (hs_not_univ hs').elim

/-- Countable pairwise disjoint unions of members of
`MeasurableSpace.DynkinSystem.fourPointFamily` remain in the family. -/
lemma MeasurableSpace.DynkinSystem.fourPointFamily_iUnion_mem {f : ℕ → Set (Fin 4)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j)))
    (hmem : ∀ n, f n ∈ MeasurableSpace.DynkinSystem.fourPointFamily) :
    (⋃ n, f n) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
  classical
  by_cases hEmpty : ∀ n, f n = ∅
  · -- If every term is empty, then so is the union.
    have hUnion : (⋃ n, f n) = ∅ := by
      ext x
      simp [hEmpty]
    simp [hUnion, MeasurableSpace.DynkinSystem.fourPointFamily]
  have hExistsNonempty : ∃ n, f n ≠ ∅ := by
    by_contra hNo
    apply hEmpty
    intro n
    by_contra hn
    exact hNo ⟨n, hn⟩
  obtain ⟨n0, hn0⟩ := hExistsNonempty
  by_cases hUniv : f n0 = univ
  · -- If one piece is already `univ`, then the whole union is `univ`.
    have hUnion : (⋃ n, f n) = univ := by
      ext x
      constructor
      · intro _
        simp
      · intro _
        have hx0 : x ∈ f n0 := by simp [hUniv]
        exact Set.mem_iUnion.mpr ⟨n0, hx0⟩
    simp [hUnion, MeasurableSpace.DynkinSystem.fourPointFamily]
  have hPartners :
      ∀ n, n ≠ n0 → f n = ∅ ∨ f n = (f n0)ᶜ := by
    intro n hn
    have hd : Disjoint (f n0) (f n) := hdisj (by simpa using hn.symm)
    exact MeasurableSpace.DynkinSystem.fourPointFamily_eq_empty_or_compl_of_disjoint
      (hmem n0) (hmem n) hn0 hUniv hd
  by_cases hSecond : ∃ n, n ≠ n0 ∧ f n ≠ ∅
  · obtain ⟨n1, hn1, hn1_nonempty⟩ := hSecond
    rcases hPartners n1 hn1 with hEmpty1 | hCompl
    · exact (hn1_nonempty hEmpty1).elim
    -- Once the complement of `f n0` appears, the union is already `univ`.
    have hUnion : (⋃ n, f n) = univ := by
      ext x
      constructor
      · intro _
        simp
      · intro _
        have hxPair : x ∈ f n0 ∪ f n1 := by
          simp [hCompl]
        rcases hxPair with hx0 | hx1
        · exact Set.mem_iUnion.mpr ⟨n0, hx0⟩
        · exact Set.mem_iUnion.mpr ⟨n1, hx1⟩
    simp [hUnion, MeasurableSpace.DynkinSystem.fourPointFamily]
  · have hRestEmpty : ∀ n, n ≠ n0 → f n = ∅ := by
      intro n hn
      rcases hPartners n hn with hEq | hEq
      · exact hEq
      · exfalso
        exact hSecond ⟨n, hn, by simpa [hEq]⟩
    -- Otherwise the first nonempty set is the whole countable disjoint union.
    have hUnion : (⋃ n, f n) = f n0 := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
        by_cases hn : n = n0
        · simpa [hn] using hxn
        · have hfn : f n = ∅ := hRestEmpty n hn
          simp [hfn] at hxn
      · intro hx
        exact Set.mem_iUnion.mpr ⟨n0, hx⟩
    simpa [hUnion] using hmem n0

/-- Realize the explicit six-set family as the underlying family of a
Dynkin system. -/
theorem MeasurableSpace.DynkinSystem.fourPointFamily_exists_dynkinSystem :
    ∃ d : DynkinSystem (Fin 4), d.Has = MeasurableSpace.DynkinSystem.fourPointFamily := by
  have hEmpty : (∅ : Set (Fin 4)) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
    simp [MeasurableSpace.DynkinSystem.fourPointFamily]
  refine ⟨
    { Has := MeasurableSpace.DynkinSystem.fourPointFamily
      has_empty := hEmpty
      has_compl := by
        intro s hs
        -- Complements remain within the six explicit members.
        exact MeasurableSpace.DynkinSystem.fourPointFamily_compl_mem hs
      has_iUnion_nat := by
        intro f hdisj hf
        -- Countable disjoint unions reduce to the explicit finite-family argument above.
        exact MeasurableSpace.DynkinSystem.fourPointFamily_iUnion_mem hdisj hf },
    rfl⟩

/-- Disjoint binary unions inside `MeasurableSpace.DynkinSystem.fourPointFamily` stay in the
family. -/
lemma MeasurableSpace.DynkinSystem.fourPointFamily_disjointUnion_mem {s t : Set (Fin 4)}
    (hs : s ∈ MeasurableSpace.DynkinSystem.fourPointFamily) (ht : t ∈ MeasurableSpace.DynkinSystem.fourPointFamily) (hdisj : Disjoint s t) :
    s ∪ t ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
  obtain ⟨d, hd⟩ := MeasurableSpace.DynkinSystem.fourPointFamily_exists_dynkinSystem
  rw [← hd] at hs ht ⊢
  exact d.has_union hs ht hdisj

/-- Finite pairwise disjoint unions of sets in `MeasurableSpace.DynkinSystem.fourPointFamily`
remain in the family. -/
lemma MeasurableSpace.DynkinSystem.fourPointFamily_biUnion_mem {ι : Type*} (S : Finset ι)
    {f : ι → Set (Fin 4)} (hmem : ∀ i ∈ S, f i ∈ MeasurableSpace.DynkinSystem.fourPointFamily)
    (hdisj : (↑S : Set ι).Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    (⋃ i ∈ S, f i) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
  classical
  induction S using Finset.induction with
  | empty =>
      -- The empty indexed union is `∅`.
      simp [MeasurableSpace.DynkinSystem.fourPointFamily]
  | @insert a S haS ih =>
      have ha : f a ∈ MeasurableSpace.DynkinSystem.fourPointFamily := hmem a (by simp)
      have hS :
          (⋃ i ∈ S, f i) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
        apply ih
        · intro i hi
          exact hmem i (by simp [hi])
        · intro i hi j hj hij
          exact hdisj (by simp [hi]) (by simp [hj]) hij
      have hdisjUnion : Disjoint (f a) (⋃ i ∈ S, f i) := by
        -- The inserted term is disjoint from each remaining piece, hence from their union.
        refine Set.disjoint_left.mpr ?_
        intro x hxa hxUnion
        rcases Set.mem_iUnion.mp hxUnion with ⟨i, hxUnion⟩
        rcases Set.mem_iUnion.mp hxUnion with ⟨hi, hxi⟩
        have hai : a ≠ i := by
          intro hEq
          subst hEq
          exact haS hi
        exact (hdisj (by simp) (by simp [hi]) hai).le_bot ⟨hxa, hxi⟩
      -- Reassociate the finite union as a binary disjoint union.
      simpa [Finset.set_biUnion_insert, haS] using
        MeasurableSpace.DynkinSystem.fourPointFamily_disjointUnion_mem ha hS hdisjUnion

/-- The explicit six-set family on `Fin 4` is a lambda-system. -/
theorem MeasurableSpace.DynkinSystem.isLambdaSystem_fourPointFamily :
    MeasureTheory.IsLambdaSystem MeasurableSpace.DynkinSystem.fourPointFamily := by
  exact MeasurableSpace.DynkinSystem.fourPointFamily_exists_dynkinSystem

/-- Λ-generation adds no new sets to the explicit six-set family. -/
theorem MeasurableSpace.DynkinSystem.generate_fourPointFamily_has_eq :
    {s : Set (Fin 4) | (DynkinSystem.generate MeasurableSpace.DynkinSystem.fourPointFamily).Has s} =
      MeasurableSpace.DynkinSystem.fourPointFamily :=
  (MeasurableSpace.DynkinSystem.exists_has_eq_iff_generate_has_eq _).mp
    MeasurableSpace.DynkinSystem.fourPointFamily_exists_dynkinSystem

/-- The six-set family on `Fin 4` is not a set algebra because it is not closed under binary unions. -/
theorem MeasurableSpace.DynkinSystem.not_isSetAlgebra_fourPointFamily :
    ¬ IsSetAlgebra MeasurableSpace.DynkinSystem.fourPointFamily := by
  classical
  intro hA
  have h03 : ({0, 3} : Set (Fin 4)) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
    simp [MeasurableSpace.DynkinSystem.fourPointFamily]
  have h01 : ({0, 1} : Set (Fin 4)) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
    simp [MeasurableSpace.DynkinSystem.fourPointFamily]
  have hUnion : ({3, 0, 1} : Set (Fin 4)) ∈ MeasurableSpace.DynkinSystem.fourPointFamily := by
    simpa [Set.union_assoc, Set.union_comm, Set.union_left_comm] using hA.union_mem h03 h01
  -- The union of two generators leaves the explicit six-set list.
  have hNotUnion : ({3, 0, 1} : Set (Fin 4)) ∉ MeasurableSpace.DynkinSystem.fourPointFamily := by
    intro h
    have h' :
        ({3, 0, 1} : Set (Fin 4)) = ∅ ∨
          ({3, 0, 1} : Set (Fin 4)) = ({0, 1} : Set (Fin 4)) ∨
            ({3, 0, 1} : Set (Fin 4)) = ({0, 3} : Set (Fin 4)) ∨
              ({3, 0, 1} : Set (Fin 4)) = ({1, 2} : Set (Fin 4)) ∨
                ({3, 0, 1} : Set (Fin 4)) = ({2, 3} : Set (Fin 4)) ∨
                  ({3, 0, 1} : Set (Fin 4)) = (univ : Set (Fin 4)) := by
      simpa [MeasurableSpace.DynkinSystem.fourPointFamily] using h
    have h0 : (0 : Fin 4) ∈ ({3, 0, 1} : Set (Fin 4)) := by simp
    have h1 : (1 : Fin 4) ∈ ({3, 0, 1} : Set (Fin 4)) := by simp
    have h3 : (3 : Fin 4) ∈ ({3, 0, 1} : Set (Fin 4)) := by simp
    have h2not : (2 : Fin 4) ∉ ({3, 0, 1} : Set (Fin 4)) := by simp
    rcases h' with h' | h' | h' | h' | h' | h'
    · have : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := by
        rw [← h']
        exact h0
      simp at this
    · have : (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := by
        rw [← h']
        exact h3
      simp at this
    · have : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := by
        rw [← h']
        exact h1
      simp at this
    · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := by
        rw [← h']
        exact h0
      simp at this
    · have : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := by
        rw [← h']
        exact h0
      simp at this
    · have : (2 : Fin 4) ∈ ({3, 0, 1} : Set (Fin 4)) := by
        rw [h']
        simp
      exact h2not this
  exact hNotUnion hUnion

namespace MeasurableSpace.DynkinSystem

/-- Every member of the six-set family on `Fin 4` that contains both `0` and `2` also contains `1`. -/
private lemma one_mem_of_zero_two_mem_fourPointFamily {t : Set (Fin 4)}
    (ht : t ∈ fourPointFamily) (h0 : (0 : Fin 4) ∈ t) (h2 : (2 : Fin 4) ∈ t) :
    (1 : Fin 4) ∈ t := by
  -- Exhaust the explicit six ambient sets.
  rcases mem_fourPointFamily_iff.mp ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h0 h2 ⊢

/-- In every universe there is a Dynkin system whose trace on a nonempty subset is the underlying
family of no Dynkin system on that subtype. -/
theorem exists_nonempty_subset_not_dynkin_trace :
    ∃ Ω' : Type u, ∃ A : Set Ω', A.Nonempty ∧ ∃ d : DynkinSystem Ω',
      ¬ ∃ dA : DynkinSystem A, dA.Has = traceOn d.Has A := by
  let e : Fin 4 ≃ ULift.{u} (Fin 4) := Equiv.ulift.symm
  let A0 : Set (Fin 4) := ({0, 1, 2} : Set (Fin 4))
  let A : Set (ULift.{u} (Fin 4)) := e '' A0
  let d0 : DynkinSystem (Fin 4) :=
    generate fourPointFamily
  let d : DynkinSystem (ULift.{u} (Fin 4)) := comapEquiv e d0
  refine ⟨ULift.{u} (Fin 4), A, ?_, d, ?_⟩
  · -- The lifted point `0` witnesses that the traced subset is nonempty.
    have h0A0 : (0 : Fin 4) ∈ A0 := by
      simp [A0]
    have h0A : e 0 ∈ A := by
      refine ⟨0, h0A0, rfl⟩
    exact ⟨e 0, h0A⟩
  · intro hdA
    rcases hdA with ⟨dA, hdA⟩
    let t0 : Set (ULift.{u} (Fin 4)) := e '' ({0, 3} : Set (Fin 4))
    let t2 : Set (ULift.{u} (Fin 4)) := e '' ({2, 3} : Set (Fin 4))
    let s0 : Set A := Subtype.val ⁻¹' t0
    let s2 : Set A := Subtype.val ⁻¹' t2
    have hd0 :
        {s : Set (Fin 4) | d0.Has s} = fourPointFamily := by
      simpa [d0] using generate_fourPointFamily_has_eq
    have ht0d0 : d0.Has ({0, 3} : Set (Fin 4)) := by
      -- Translate the finite generator membership through the explicit six-set family.
      have ht0d0' : ({0, 3} : Set (Fin 4)) ∈ {s : Set (Fin 4) | d0.Has s} := by
        rw [hd0]
        simp [fourPointFamily]
      exact ht0d0'
    have ht2d0 : d0.Has ({2, 3} : Set (Fin 4)) := by
      -- The second witness comes from the same explicit family.
      have ht2d0' : ({2, 3} : Set (Fin 4)) ∈ {s : Set (Fin 4) | d0.Has s} := by
        rw [hd0]
        simp [fourPointFamily]
      exact ht2d0'
    have ht0 : d.Has t0 := by
      -- Pull the ambient witness set to the lifted universe.
      exact (has_comapEquiv e d0).mpr (by simpa only [t0, e.preimage_image] using ht0d0)
    have ht2 : d.Has t2 := by
      -- Pull the second ambient witness set to the lifted universe.
      exact (has_comapEquiv e d0).mpr (by simpa only [t2, e.preimage_image] using ht2d0)
    have hs0Trace : s0 ∈ traceOn d.Has A := by
      exact mem_traceOn_iff.mpr ⟨t0, ht0, rfl⟩
    have hs2Trace : s2 ∈ traceOn d.Has A := by
      exact mem_traceOn_iff.mpr ⟨t2, ht2, rfl⟩
    have hsDisjoint : Disjoint s0 s2 := by
      -- Inside `A = {0,1,2}`, the lifted traces are just the singletons `{0}` and `{2}`.
      rw [Set.disjoint_left]
      intro x hx0 hx2
      rcases x.property with ⟨a, ha, hax⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by
        simpa [A0] using ha
      have hx0' : e a ∈ t0 := by
        simpa [s0, hax] using hx0
      have hx2' : e a ∈ t2 := by
        simpa [s2, hax] using hx2
      have hx0'' : a = 0 ∨ a = 3 := by
        simpa [t0] using hx0'
      have hx2'' : a = 2 ∨ a = 3 := by
        simpa [t2] using hx2'
      rcases ha' with rfl | rfl | rfl <;> simp at hx0'' hx2''
    have hs0Dynkin : dA.Has s0 := by
      rw [hdA]
      exact hs0Trace
    have hs2Dynkin : dA.Has s2 := by
      rw [hdA]
      exact hs2Trace
    have hsUnionDynkin : dA.Has (s0 ∪ s2) := by
      -- Any Dynkin system on the subtype must contain the union of disjoint members.
      exact dA.has_union hs0Dynkin hs2Dynkin hsDisjoint
    have hsUnionTrace : (s0 ∪ s2) ∈ traceOn d.Has A := by
      rw [← hdA]
      exact hsUnionDynkin
    rcases mem_traceOn_iff.mp hsUnionTrace with ⟨u, hu, hu_eq⟩
    have hu0 : e ⁻¹' u ∈ fourPointFamily := by
      -- Convert the lifted ambient member back to the explicit six-set family on `Fin 4`.
      have hu' : d0.Has (e ⁻¹' u) := (has_comapEquiv e d0).mp hu
      rw [← hd0]
      exact hu'
    have h0A0 : (0 : Fin 4) ∈ A0 := by
      simp [A0]
    have h1A0 : (1 : Fin 4) ∈ A0 := by
      simp [A0]
    have h2A0 : (2 : Fin 4) ∈ A0 := by
      simp [A0]
    let x0 : A := ⟨e 0, ⟨0, h0A0, rfl⟩⟩
    let x1 : A := ⟨e 1, ⟨1, h1A0, rfl⟩⟩
    let x2 : A := ⟨e 2, ⟨2, h2A0, rfl⟩⟩
    have hx0Union : x0 ∈ s0 ∪ s2 := by
      simp [s0, s2, t0, t2, x0]
    have hx2Union : x2 ∈ s0 ∪ s2 := by
      simp [s0, s2, t0, t2, x2]
    have hx1Union : x1 ∉ s0 ∪ s2 := by
      simp [s0, s2, t0, t2, x1]
    have hx0u : x0 ∈ Subtype.val ⁻¹' u := by
      rw [← hu_eq]
      exact hx0Union
    have hx2u : x2 ∈ Subtype.val ⁻¹' u := by
      rw [← hu_eq]
      exact hx2Union
    have hx1u : x1 ∉ Subtype.val ⁻¹' u := by
      rw [← hu_eq]
      exact hx1Union
    have huContains0 : (0 : Fin 4) ∈ e ⁻¹' u := by
      -- Read membership of `x0` back in the original four-point space.
      simpa [x0] using hx0u
    have huContains2 : (2 : Fin 4) ∈ e ⁻¹' u := by
      -- The same translation works for the lifted point `2`.
      simpa [x2] using hx2u
    have huNotContains1 : (1 : Fin 4) ∉ e ⁻¹' u := by
      -- The trace union omits the lifted point `1`.
      simpa [x1] using hx1u
    have huContains1 : (1 : Fin 4) ∈ e ⁻¹' u := by
      -- The explicit six-set family has no member whose trace on `{0,1,2}` is `{0,2}`.
      exact one_mem_of_zero_two_mem_fourPointFamily hu0 huContains0 huContains2
    exact huNotContains1 huContains1

end MeasurableSpace.DynkinSystem
