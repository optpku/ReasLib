/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.SetAlgebra
public import ReasLib.Data.Set.Trace
public import Mathlib.Order.SupClosed
import Mathlib.Data.Set.Finite.Lattice
import ReasLib.Set.FamilyClosure

/-!
# Algebras of sets

A set algebra is a set ring containing the whole space. Equivalently, it
contains the whole space and is closed under complements and binary
intersections. Measurable sets form a set algebra, and traces of set algebras
are set algebras on the corresponding subtypes. On a finite ambient type,
every set algebra is closed under countable unions.
-/

public section

namespace MeasureTheory

universe u

/-- A family of subsets is a set algebra exactly when it is a ring of sets containing the whole
space. In such a ring, taking the difference from the whole space gives closure under complement. -/
theorem isSetAlgebra_iff_univ_mem_and_isSetRing {Ω : Type u} {A : Set (Set Ω)} :
    IsSetAlgebra A ↔ Set.univ ∈ A ∧ IsSetRing A := by
  constructor
  · intro hA
    exact ⟨hA.univ_mem, hA.isSetRing⟩
  · rintro ⟨huniv, hRing⟩
    refine
      { empty_mem := hRing.empty_mem
        compl_mem := ?_
        union_mem := hRing.union_mem }
    intro s hs
    simpa only [Set.compl_eq_univ_sdiff] using hRing.sdiff_mem huniv hs

/-- A family of sets contains the whole space and is closed under complements and binary
intersections. -/
@[expose] def UnivComplInterClosed {Ω : Type u} (A : Set (Set Ω)) : Prop :=
  Set.univ ∈ A ∧ Set.MapsTo (fun s : Set Ω => sᶜ) A A ∧ InfClosed A

/-- A set algebra contains the whole space and is closed under complements and binary
intersections. -/
theorem IsSetAlgebra.univComplInterClosed {Ω : Type u} {A : Set (Set Ω)}
    (hA : IsSetAlgebra A) : UnivComplInterClosed A := by
  refine ⟨hA.univ_mem, ?_, ?_⟩
  · intro s hs
    exact hA.compl_mem hs
  · intro s hs t ht
    exact hA.inter_mem hs ht

/-- A complement-closed family containing the whole space also contains the empty set. -/
theorem UnivComplInterClosed.empty_mem {Ω : Type u} {A : Set (Set Ω)}
    (hA : UnivComplInterClosed A) : (∅ : Set Ω) ∈ A := by
  rcases hA with ⟨huniv, hCompl, _⟩
  simpa only [Set.compl_univ] using hCompl huniv

/-- A family closed under complements and binary intersections contains the union of any two of
its members. -/
theorem UnivComplInterClosed.union_mem {Ω : Type u} {A : Set (Set Ω)}
    (hA : UnivComplInterClosed A) {s t : Set Ω} (hs : s ∈ A) (ht : t ∈ A) :
    s ∪ t ∈ A := by
  rcases hA with ⟨_, hCompl, hInter⟩
  have hUnion : SupClosed A :=
    (ReasLib.infClosed_iff_supClosed_of_mapsTo_compl hCompl).mp hInter
  exact hUnion hs ht

/-- A family containing the whole space and closed under complements and binary intersections is
a set algebra. -/
theorem UnivComplInterClosed.isSetAlgebra {Ω : Type u} {A : Set (Set Ω)}
    (hA : UnivComplInterClosed A) : IsSetAlgebra A where
  empty_mem := hA.empty_mem
  compl_mem := by
    intro s hs
    exact hA.2.1 hs
  union_mem := by
    intro s t hs ht
    exact hA.union_mem hs ht

/-- A family of subsets is a set algebra if and only if it contains the whole space and is closed
under complements and binary intersections. -/
theorem isSetAlgebra_iff_univ_mem_compl_inter {Ω : Type u} {A : Set (Set Ω)} :
    IsSetAlgebra A ↔ UnivComplInterClosed A :=
  ⟨IsSetAlgebra.univComplInterClosed, UnivComplInterClosed.isSetAlgebra⟩

open scoped MeasureTheory

/-- The measurable sets of a measurable space form a set algebra: they contain the empty set and
the whole space and are closed under complements and finite unions. -/
theorem isSetAlgebra_measurableSet {Ω : Type u} (m : MeasurableSpace Ω) :
    IsSetAlgebra {s : Set Ω | MeasurableSet[m] s} := by
  refine { empty_mem := MeasurableSet.empty, compl_mem := ?_, union_mem := ?_ }
  · intro s hs
    exact MeasurableSet.compl hs
  · intro s t hs ht
    exact MeasurableSet.union hs ht

/-- On a finite ambient type, an algebra of sets is closed under countable unions since each
such union reduces to a finite subunion. -/
theorem IsSetAlgebra.iUnion_mem_of_finite {Ω : Type u} {A : Set (Set Ω)} [Finite Ω]
    (hA : IsSetAlgebra A) (s : ℕ → Set Ω) (hs : ∀ n, s n ∈ A) :
    (⋃ n, s n) ∈ A := by
  classical
  have hfin : (⋃ n, s n : Set Ω).Finite := Set.finite_univ.subset (Set.subset_univ _)
  obtain ⟨I, hIfin, hIcover⟩ := Set.finite_subset_iUnion hfin (t := s) Set.Subset.rfl
  have hsubset : (⋃ n, s n : Set Ω) ⊆ ⋃ i ∈ hIfin.toFinset, s i := by
    simpa only [Set.Finite.mem_toFinset] using hIcover
  have hsuperset : (⋃ i ∈ hIfin.toFinset, s i : Set Ω) ⊆ ⋃ n, s n :=
    Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion s i
  rw [Set.Subset.antisymm hsubset hsuperset]
  exact hA.biUnion_mem hIfin.toFinset (fun i _ ↦ hs i)

-- Proof sketch: pull back `∅`, complements, and binary unions along the subtype inclusion.
/-- Restricting a set algebra `C` to any subset `A` yields a set algebra on the subtype `A`. -/
theorem IsSetAlgebra.traceOn {Ω : Type u} (A : Set Ω) (C : Set (Set Ω)) (hC : IsSetAlgebra C) :
    IsSetAlgebra (Set.traceOn C A) := by
  refine
    { empty_mem := ?_
      compl_mem := ?_
      union_mem := ?_ }
  · exact Set.mem_traceOn_iff.mpr ⟨∅, hC.empty_mem, by ext x; simp⟩
  · intro s hs
    rcases Set.mem_traceOn_iff.mp hs with ⟨t, ht, rfl⟩
    exact Set.mem_traceOn_iff.mpr ⟨tᶜ, hC.compl_mem ht, by ext x; simp⟩
  · intro s t hs ht
    rcases Set.mem_traceOn_iff.mp hs with ⟨u, hu, rfl⟩
    rcases Set.mem_traceOn_iff.mp ht with ⟨v, hv, rfl⟩
    exact Set.mem_traceOn_iff.mpr ⟨u ∪ v, hC.union_mem hu hv, by ext x; simp⟩

end MeasureTheory
