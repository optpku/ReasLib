module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.SupClosed
import ReasLib.Set.FamilyClosure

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

end MeasureTheory
