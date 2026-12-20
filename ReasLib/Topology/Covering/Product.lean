/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Covering.PathConnected

/-!
# Products of covering maps

The fiber of a product map over a pair of base points is homeomorphic to
the product of the two factor fibers. Taking products of local
trivializations gives an evenly covered product neighborhood, which is
path-connected if both factor neighborhoods are path-connected. Thus
products preserve both covering maps and path-connected covering maps.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 3.1.
-/

public section

variable {E₁ B₁ E₂ B₂ : Type*}
variable [TopologicalSpace E₁] [TopologicalSpace B₁] [TopologicalSpace E₂] [TopologicalSpace B₂]
variable {p : E₁ → B₁} {q : E₂ → B₂} {b₁ : B₁} {b₂ : B₂}

/-- The fiber of a product map over a pair is homeomorphic to the product of the factor fibers. -/
private def prodFiberHomeomorph (b₁ : B₁) (b₂ : B₂) :
    (p ⁻¹' ({b₁} : Set B₁)) × (q ⁻¹' ({b₂} : Set B₂)) ≃ₜ
      Prod.map p q ⁻¹' ({(b₁, b₂)} : Set (B₁ × B₂)) :=
  (Homeomorph.Set.prod _ _).symm.trans <| Homeomorph.setCongr <| by
    rw [← Set.singleton_prod_singleton, Set.preimage_prod_map_prod]

omit [TopologicalSpace B₁] [TopologicalSpace B₂] in
private theorem discreteTopology_prodFiber
    [hp : DiscreteTopology (p ⁻¹' ({b₁} : Set B₁))]
    [hq : DiscreteTopology (q ⁻¹' ({b₂} : Set B₂))] :
    DiscreteTopology (Prod.map p q ⁻¹' ({(b₁, b₂)} : Set (B₁ × B₂))) :=
  (prodFiberHomeomorph b₁ b₂).discreteTopology

/-- The product of two local trivializations gives a trivialization over the product neighborhood. -/
private def evenlyCoveredProdHomeomorph {U₁ : Set B₁} {U₂ : Set B₂}
    (H₁ : p ⁻¹' U₁ ≃ₜ U₁ × (p ⁻¹' ({b₁} : Set B₁)))
    (H₂ : q ⁻¹' U₂ ≃ₜ U₂ × (q ⁻¹' ({b₂} : Set B₂))) :
    ↑(Prod.map p q ⁻¹' (U₁ ×ˢ U₂)) ≃ₜ
      ↑(U₁ ×ˢ U₂) × (Prod.map p q ⁻¹' ({(b₁, b₂)} : Set (B₁ × B₂))) :=
  (Homeomorph.setCongr (Set.preimage_prod_map_prod p q U₁ U₂)).trans <|
    (Homeomorph.Set.prod (p ⁻¹' U₁) (q ⁻¹' U₂)).trans <|
      (H₁.prodCongr H₂).trans <|
        (Homeomorph.prodProdProdComm U₁ (p ⁻¹' ({b₁} : Set B₁)) U₂
          (q ⁻¹' ({b₂} : Set B₂))).trans <|
          Homeomorph.prodCongr (Homeomorph.Set.prod U₁ U₂).symm
            (prodFiberHomeomorph b₁ b₂)

private theorem evenlyCoveredProdHomeomorph_fst {U₁ : Set B₁} {U₂ : Set B₂}
    {H₁ : p ⁻¹' U₁ ≃ₜ U₁ × (p ⁻¹' ({b₁} : Set B₁))}
    {H₂ : q ⁻¹' U₂ ≃ₜ U₂ × (q ⁻¹' ({b₂} : Set B₂))}
    (hH₁ : ∀ x, (H₁ x).1.1 = p x) (hH₂ : ∀ x, (H₂ x).1.1 = q x)
    (x : Prod.map p q ⁻¹' (U₁ ×ˢ U₂)) :
    ((evenlyCoveredProdHomeomorph H₁ H₂ x).1 : B₁ × B₂) = Prod.map p q x := by
  apply Prod.ext
  · exact hH₁ ⟨x.1.1, x.2.1⟩
  · exact hH₂ ⟨x.1.2, x.2.2⟩

/-- The product of two evenly covered neighborhoods is evenly covered for the product map,
with fiber the preimage of the pair of base points. -/
theorem IsEvenlyCovered.prodMap
    (hp : IsEvenlyCovered p b₁ (p ⁻¹' ({b₁} : Set B₁)))
    (hq : IsEvenlyCovered q b₂ (q ⁻¹' ({b₂} : Set B₂))) :
    IsEvenlyCovered (Prod.map p q) (b₁, b₂)
      (Prod.map p q ⁻¹' ({(b₁, b₂)} : Set (B₁ × B₂))) := by
  rcases hp with ⟨hpdisc, U₁, hb₁U₁, hU₁, hpU₁, H₁, hH₁⟩
  rcases hq with ⟨hqdisc, U₂, hb₂U₂, hU₂, hqU₂, H₂, hH₂⟩
  exact ⟨discreteTopology_prodFiber (hp := hpdisc) (hq := hqdisc),
    U₁ ×ˢ U₂, ⟨hb₁U₁, hb₂U₂⟩, hU₁.prod hU₂,
    Set.preimage_prod_map_prod p q U₁ U₂ ▸ hpU₁.prod hqU₂,
    evenlyCoveredProdHomeomorph H₁ H₂, evenlyCoveredProdHomeomorph_fst hH₁ hH₂⟩

/-- The product of path-connected evenly covered neighborhoods is path-connected and evenly
covered for the product map. -/
theorem IsPathConnectedEvenlyCovered.prodMap
    (hp : IsPathConnectedEvenlyCovered p b₁) (hq : IsPathConnectedEvenlyCovered q b₂) :
    IsPathConnectedEvenlyCovered (Prod.map p q) (b₁, b₂) := by
  rcases hp with ⟨hpdisc, U₁, hb₁U₁, hU₁, hU₁Path, hpU₁, H₁, hH₁⟩
  rcases hq with ⟨hqdisc, U₂, hb₂U₂, hU₂, hU₂Path, hqU₂, H₂, hH₂⟩
  exact ⟨discreteTopology_prodFiber (hp := hpdisc) (hq := hqdisc),
    U₁ ×ˢ U₂, ⟨hb₁U₁, hb₂U₂⟩, hU₁.prod hU₂, hU₁Path.prod hU₂Path,
    Set.preimage_prod_map_prod p q U₁ U₂ ▸ hpU₁.prod hqU₂,
    evenlyCoveredProdHomeomorph H₁ H₂, evenlyCoveredProdHomeomorph_fst hH₁ hH₂⟩

/-- The product of two covering maps is a covering map. -/
theorem IsCoveringMap.prodMap (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    IsCoveringMap (Prod.map p q) := by
  rintro ⟨b₁, b₂⟩
  exact (hp b₁).prodMap (hq b₂)

/-- The product of two path-connected covering maps is a path-connected covering map. -/
theorem IsPathConnectedCoveringMap.prodMap
    (hp : IsPathConnectedCoveringMap p) (hq : IsPathConnectedCoveringMap q) :
    IsPathConnectedCoveringMap (Prod.map p q) := by
  refine ⟨hp.surjective.prodMap hq.surjective, ?_⟩
  rintro ⟨b₁, b₂⟩
  exact (hp.2 b₁).prodMap (hq.2 b₂)
