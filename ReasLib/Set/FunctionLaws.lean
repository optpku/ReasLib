module

public import Mathlib.Data.Set.Function

@[expose] public section

namespace ReasLib

/-- For a function `f : A → B` and subsets `C, D` of `B`,
`f ⁻¹'(C ∪ D) = f ⁻¹' C ∪ f ⁻¹' D`, `f ⁻¹'(C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D`, and
`f ⁻¹'(Cᶜ) = (f ⁻¹' C)ᶜ`. -/
theorem preimage_union_inter_compl {f : α → β} {C D : Set β} :
    f ⁻¹' (C ∪ D) = f ⁻¹' C ∪ f ⁻¹' D ∧
      f ⁻¹' (C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D ∧
        f ⁻¹' (Cᶜ) = (f ⁻¹' C)ᶜ := by
  constructor
  · ext x
    simp
  · constructor
    · ext x
      simp
    · ext x
      simp

/-- For a function `f : A → B` and subsets `C, D` of `A`,
`f (C ∪ D) = f (C) ∪ f (D)` and `f (C ∩ D) ⊆ f (C) ∩ f (D)`. -/
theorem image_union_inter_subset {f : α → β} {C D : Set α} :
    f '' (C ∪ D) = f '' C ∪ f '' D ∧
      f '' (C ∩ D) ⊆ f '' C ∩ f '' D := by
  constructor
  · simpa using (Set.image_union (f := f) (s := C) (t := D))
  · simpa using (Set.image_inter_subset (f := f) (s := C) (t := D))


end ReasLib

end
