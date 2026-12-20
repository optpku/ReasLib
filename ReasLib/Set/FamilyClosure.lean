/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Order.CountableSupClosed
public import Mathlib.Order.Disjointed
public import Mathlib.Order.SupClosed

/-!
# Closure properties of families of sets

For families containing the empty set, the π-system condition is equivalent to closure
under binary intersections. For families closed under complements, De Morgan's laws
equate closure under unions with closure under intersections, both for pairs and for
countable subfamilies.

Closure under set differences gives closure under binary intersections and keeps the
canonical disjoint pieces of an indexed family in the original family. Together with
closure under nonempty countable unions, it also gives closure under nonempty
countable intersections.
-/

@[expose] public section

section

open Set

universe u

variable {X : Type u} {A : Set (Set X)}

/-- A family closed under all binary intersections is a π-system. -/
theorem InfClosed.isPiSystem (hA : InfClosed A) : IsPiSystem A := by
  intro s hs t ht _
  exact hA hs ht

/-- A π-system containing the empty set is closed under all binary intersections. -/
theorem IsPiSystem.infClosed (hA : IsPiSystem A) (hEmpty : (∅ : Set X) ∈ A) :
    InfClosed A := by
  intro s hs t ht
  change s ∩ t ∈ A
  by_cases hst : (s ∩ t).Nonempty
  · exact hA s hs t ht hst
  · rw [not_nonempty_iff_eq_empty] at hst
    rwa [hst]

/-- A family of sets is difference-closed if it contains the difference of any two of its members. -/
structure IsDiffClosed (A : Set (Set X)) : Prop where
  diff_mem : ∀ ⦃s t : Set X⦄, s ∈ A → t ∈ A → s \ t ∈ A

/-- The intersection of two difference-closed families is difference-closed. -/
def IsDiffClosed.inter {B : Set (Set X)} (hA : IsDiffClosed A) (hB : IsDiffClosed B) :
    IsDiffClosed (A ∩ B) where
  diff_mem := by
    intro s t hs ht
    change s ∈ A ∧ s ∈ B at hs
    change t ∈ A ∧ t ∈ B at ht
    change s \ t ∈ A ∧ s \ t ∈ B
    exact ⟨hA.diff_mem hs.1 ht.1, hB.diff_mem hs.2 ht.2⟩

end

namespace ReasLib

open Set

universe u

variable {α : Type u}

/-- A family `A` is closed under countable intersections if the intersection of every countable
subfamily belongs to `A`, including the intersection of the empty subfamily. -/
def CountableInterClosed (A : Set (Set α)) : Prop :=
  ∀ ⦃S : Set (Set α)⦄, S.Countable → S ⊆ A → ⋂₀ S ∈ A

/-- A family `A` is closed under countable unions if the union of every countable subfamily
belongs to `A`, including the union of the empty subfamily. -/
def CountableUnionClosed (A : Set (Set α)) : Prop :=
  ∀ ⦃S : Set (Set α)⦄, S.Countable → S ⊆ A → ⋃₀ S ∈ A

/-- The image of a subfamily `S ⊆ A` under complement is contained in `A` whenever
`A` is closed under complements. -/
lemma compl_image_subset_of_mapsTo {A S : Set (Set α)}
    (hA : MapsTo compl A A) (hS : S ⊆ A) : compl '' S ⊆ A :=
  (hA.mono_left hS).image_subset

/-- A family closed under complements is closed under binary intersections if and only if
it is closed under binary unions, by De Morgan's laws. -/
theorem infClosed_iff_supClosed_of_mapsTo_compl {A : Set (Set α)} (hA : MapsTo compl A A) :
    InfClosed A ↔ SupClosed A := by
  constructor
  · intro hInter s hs t ht
    change s ∪ t ∈ A
    have h_union_compl : (s ∪ t)ᶜ ∈ A := by
      rw [Set.compl_union]
      exact hInter (hA hs) (hA ht)
    simpa only [compl_compl] using hA h_union_compl
  · intro hUnion s hs t ht
    change s ∩ t ∈ A
    have h_inter_compl : (s ∩ t)ᶜ ∈ A := by
      rw [Set.compl_inter]
      exact hUnion (hA hs) (hA ht)
    simpa only [compl_compl] using hA h_inter_compl

/-- A family closed under complements is closed under countable intersections if and only if
it is closed under countable unions. De Morgan's laws apply to the image of each countable
subfamily under complement. -/
theorem countableInterClosed_iff_countableUnionClosed_of_mapsTo_compl
    {A : Set (Set α)} (hA : MapsTo compl A A) :
    CountableInterClosed A ↔ CountableUnionClosed A := by
  constructor
  · intro hInter S hS hSA
    have h_compl_countable : (compl '' S).Countable := hS.image (fun s : Set α ↦ sᶜ)
    have h_compl_subset : compl '' S ⊆ A := compl_image_subset_of_mapsTo hA hSA
    have h_sInter_compl : ⋂₀ (compl '' S) ∈ A := hInter h_compl_countable h_compl_subset
    rw [Set.sUnion_eq_compl_sInter_compl]
    exact hA h_sInter_compl
  · intro hUnion S hS hSA
    have h_compl_countable : (compl '' S).Countable := hS.image (fun s : Set α ↦ sᶜ)
    have h_compl_subset : compl '' S ⊆ A := compl_image_subset_of_mapsTo hA hSA
    have h_sUnion_compl : ⋃₀ (compl '' S) ∈ A := hUnion h_compl_countable h_compl_subset
    rw [Set.sInter_eq_compl_sUnion_compl]
    exact hA h_sUnion_compl

section

variable {X : Type u} {A : Set (Set X)}

/-- For a family containing the empty set, the π-system condition is equivalent to closure
under all binary intersections. -/
theorem isPiSystem_iff_infClosed_of_empty_mem (hEmpty : (∅ : Set X) ∈ A) :
    IsPiSystem A ↔ InfClosed A :=
  ⟨fun hA ↦ hA.infClosed hEmpty, InfClosed.isPiSystem⟩

/-- A family is closed under intersections of nonempty countable subfamilies if and only if
it contains the intersection of every natural-number sequence of its members. -/
theorem countableInfClosed_iff_iInter_mem :
    CountableInfClosed A ↔ ∀ s : ℕ → Set X, (∀ n, s n ∈ A) → (⋂ n, s n) ∈ A :=
  ⟨fun hA _ hs ↦ hA.iInf_mem hs, CountableInfClosed.of_iInf_mem⟩

/-- A family is closed under unions of nonempty countable subfamilies if and only if
it contains the union of every natural-number sequence of its members. -/
theorem countableSupClosed_iff_iUnion_mem :
    CountableSupClosed A ↔ ∀ s : ℕ → Set X, (∀ n, s n ∈ A) → (⋃ n, s n) ∈ A :=
  ⟨fun hA _ hs ↦ hA.iSup_mem hs, CountableSupClosed.of_iSup_mem⟩

/-- A family of sets is complement-closed if it contains the complement of each of its members. -/
def IsComplClosed (A : Set (Set X)) : Prop :=
  ∀ ⦃s : Set X⦄, s ∈ A → sᶜ ∈ A

end

end ReasLib

section

open Set

universe u v

/-- The intersection of a sequence of sets is its head minus the union of the differences
between the head and each successor term. -/
lemma Set.iInter_eq_head_sdiff_iUnion_tail_sdiff {Ω : Type u} (s : ℕ → Set Ω) :
    (⋂ n, s n) = s 0 \ ⋃ n, (s 0 \ s (n + 1)) := by
  ext x
  constructor
  · intro hx
    -- Unpack the intersection so we can isolate the head set and exclude each tail difference.
    have hx' : ∀ n, x ∈ s n := by
      simpa only [mem_iInter] using hx
    refine ⟨hx' 0, ?_⟩
    intro hxUnion
    rcases mem_iUnion.mp hxUnion with ⟨n, hn⟩
    exact hn.2 (hx' (n + 1))
  · intro hx
    rcases hx with ⟨hx0, hxnot⟩
    -- Recover every tail membership by contradiction from the excluded differences.
    have hx' : ∀ n, x ∈ s n := by
      intro n
      cases n with
      | zero => exact hx0
      | succ k =>
          by_contra hmem
          apply hxnot
          exact mem_iUnion.mpr ⟨k, ⟨hx0, hmem⟩⟩
    simpa only [mem_iInter] using hx'

/-- The disjointed family of members of a difference-closed family still consists of members
of that family. -/
lemma IsDiffClosed.disjointed_mem {Ω : Type u} {A : Set (Set Ω)} (hA : IsDiffClosed A)
    {ι : Type v} [Preorder ι] [LocallyFiniteOrderBot ι] {s : ι → Set Ω}
    (hs : ∀ i, s i ∈ A) : ∀ i, disjointed s i ∈ A := by
  intro i
  -- The `disjointed` construction is obtained by repeatedly subtracting earlier sets.
  refine disjointedRec (f := s) ?_ (hs i)
  intro t j ht
  exact hA.diff_mem ht (hs j)

/-- A family closed under set difference is closed under binary intersections. -/
theorem IsDiffClosed.infClosed {Ω : Type u} {A : Set (Set Ω)}
    (hA : IsDiffClosed A) : InfClosed A := by
  intro s hs t ht
  change s ∩ t ∈ A
  rw [← Set.sdiff_sdiff_right_self s t]
  exact hA.diff_mem hs (hA.diff_mem hs ht)

/-- A family closed under set difference and nonempty countable unions is closed under
nonempty countable intersections. -/
theorem IsDiffClosed.countableInfClosed {Ω : Type u}
    {A : Set (Set Ω)} (hA : IsDiffClosed A) (hσA : CountableSupClosed A) :
    CountableInfClosed A := by
  refine CountableInfClosed.of_iInf_mem ?_
  intro s hs
  change (⋂ n, s n) ∈ A
  -- Rewrite the countable intersection into a difference from the head set.
  rw [Set.iInter_eq_head_sdiff_iUnion_tail_sdiff]
  -- The head set belongs to `A`, and so does the countable union of all tail differences.
  refine hA.diff_mem (hs 0) ?_
  refine hσA.iSup_mem (A := fun n : ℕ ↦ s 0 \ s (n + 1)) ?_
  intro n
  exact hA.diff_mem (hs 0) (hs (n + 1))

namespace ReasLib

/-- `t` is a disjoint-union decomposition in `A` of the union of the family `s`. -/
structure IsDisjointUnionDecomposition {ι : Type v} {Ω : Type u}
    (A : Set (Set Ω)) (s t : ι → Set Ω) : Prop where
  mem : ∀ i, t i ∈ A
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (t i) (t j)
  iUnion_eq : (⋃ i, t i) = ⋃ i, s i

/-- The canonical `disjointed` family gives a disjoint decomposition of the union of `s`
within the difference-closed family `A`. -/
def IsDisjointUnionDecomposition.ofDisjointed {Ω : Type u} {A : Set (Set Ω)}
    {ι : Type v} [LinearOrder ι] [LocallyFiniteOrderBot ι] (hA : IsDiffClosed A)
    {s : ι → Set Ω} (hs : ∀ i, s i ∈ A) :
    IsDisjointUnionDecomposition A s (disjointed s) where
  mem := hA.disjointed_mem hs
  pairwiseDisjoint := by simpa [Function.onFun] using disjoint_disjointed s
  iUnion_eq := iUnion_disjointed (f := s)

end ReasLib

end
