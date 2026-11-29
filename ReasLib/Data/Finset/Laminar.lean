module

public import Mathlib.Data.Finset.Image

public section

variable {V : Type*} [DecidableEq V]

/-- A finite family of subsets of `V` is laminar when any two members with nonempty intersection
are nested. -/
@[expose] def Finset.IsLaminar (𝒮 : Finset (Finset V)) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ∈ 𝒮 → T ∈ 𝒮 → (S ∩ T).Nonempty → S ⊆ T ∨ T ⊆ S

/-- Relabeling every member of a laminar family along an equivalence
preserves laminarity. -/
theorem Finset.IsLaminar.image_finsetCongr {γ β : Type*}
    [DecidableEq γ] [DecidableEq β] (e : γ ≃ β)
    {𝒮 : Finset (Finset γ)} (h𝒮 : Finset.IsLaminar 𝒮) :
    Finset.IsLaminar (𝒮.image (e.finsetCongr)) := by
  intro S T hS hT hST
  rcases Finset.mem_image.1 hS with ⟨S', hS', hSdef⟩
  rcases Finset.mem_image.1 hT with ⟨T', hT', hTdef⟩
  subst hSdef hTdef
  have hST' : (S' ∩ T').Nonempty := by
    rcases hST with ⟨b, hb⟩
    refine ⟨e.symm b, ?_⟩
    simpa only [Finset.mem_inter, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hb
  rcases h𝒮 hS' hT' hST' with hsub | hsub
  · left
    intro b hb
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv] at hb ⊢
    exact hsub hb
  · right
    intro b hb
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv] at hb ⊢
    exact hsub hb
