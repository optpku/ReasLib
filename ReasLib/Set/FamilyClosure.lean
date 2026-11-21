module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice
public import Mathlib.Order.SupClosed

@[expose] public section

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

end ReasLib
