/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Function

/-!
# Images and preimages of sets

Preimages preserve unions, intersections, and complements. Direct images preserve
unions, and the image of an intersection is contained in the intersection of the
images. For a subset of a product, membership in the first-coordinate projection
means that some second coordinate gives a pair in the subset.
-/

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

/-- A point lies in `Prod.fst '' S` exactly when it is the first coordinate of some point of `S`. -/
theorem mem_image_fst_iff
    {S : Set (α × β)}
    {x : α} :
    x ∈ Prod.fst '' S ↔ ∃ y : β, (x, y) ∈ S := by
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    exact ⟨xy.2, hxy⟩
  · rintro ⟨y, hxy⟩
    exact ⟨(x, y), hxy, rfl⟩

end
