/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Topology.Covering.Connected
public import ReasLib.Topology.Covering.UniversalOrbit
public import ReasLib.CategoryTheory.Action.OrbitCategory.OrbitSpace

/-!
# Classification of connected coverings by a universal cover

Given a universal covering `p : E → B` with locally path-connected total space and
a point `e : E`, the subgroup `H` of the fundamental group at `p e` acts on `E`
by deck transformations. The quotient covering `E / H → B` has fundamental-group
image `H` at the orbit of `e`.

The functor taking each subgroup to this covering and each equivariant coset map
to its induced map of coverings is an equivalence from the orbit category of
the fundamental group to the category of connected coverings over `B`.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 8.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped FundamentalGroup

variable {B : Type u} [TopologicalSpace B]

namespace IsUniversalCoveringMap

variable {E : Type u} [TopologicalSpace E] [LocallyPathConnectedSpace E] {p : C(E, B)}

/-- The orbit-space map attached to an orbit-category morphism between subgroups of the deck
group of a universal cover. -/
noncomputable def universalCoverOrbitMap
    (hp : IsUniversalCoveringMap p) (e : E)
    {H K : O(FundamentalGroup B (p e))} (α : H ⟶ K) :
    C(universalCoverOrbit hp e H, universalCoverOrbit hp e K) :=
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitMap.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitMap.
  letI := universalCoverDeckContinuousConstSMul hp e
  CategoryTheory.OrbitCategory.orbitSpaceMap (FundamentalGroup B (p e)) E α

/-- The connected covering space over `B` represented by the subgroup `H` of the deck group of a
universal cover. -/
noncomputable def universalCoverOrbitCovering
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    ConnectedCoveringSpace B :=
  ⟨Over.mk (TopCat.ofHom (universalCoverOrbitProjection hp e H)),
    ⟨universalCoverOrbitProjection_isPathConnectedCoveringMap hp e H,
      universalCoverOrbit_pathConnectedSpace hp e H⟩⟩

/-- The canonical coset-to-orbit map based at `e` lands in the fiber
of `E / K → B` over `p e`. -/
private theorem universalCoverOrbitPointMap_mem_fiber
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e)))
    (q : FundamentalGroup B (p e) ⧸ K) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitPointMap_mem_fiber.
    letI := universalCoverDeckMulAction hp e
    universalCoverOrbitProjection hp e K
        (CategoryTheory.OrbitCategory.orbitSpacePointMap
          (G := FundamentalGroup B (p e)) (X := E) (K := K) e q) = p e := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitPointMap_mem_fiber.
  letI := universalCoverDeckMulAction hp e
  refine Quotient.inductionOn' q ?_
  intro γ
  rw [CategoryTheory.OrbitCategory.orbitSpacePointMap_apply_mk, universalCoverOrbitProjection_mk]
  exact apply_universalCoverDeck_smul hp e γ⁻¹ e

/-- The canonical orbit-fiber point represented by a coset of
`π₁(B, p e)` over `K` in `E / K` is the orbit class of the corresponding deck translate of `e`. -/
private noncomputable def universalCoverOrbitFiberPointMap
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e))) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap.
    letI := universalCoverDeckMulAction hp e
    FundamentalGroup B (p e) ⧸ K →
      (universalCoverOrbitProjection hp e K) ⁻¹' {p e} :=
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap.
  letI := universalCoverDeckMulAction hp e
  fun q ↦
    ⟨CategoryTheory.OrbitCategory.orbitSpacePointMap
      (G := FundamentalGroup B (p e)) (X := E) (K := K) e q,
      universalCoverOrbitPointMap_mem_fiber hp e K q⟩

/-- Because the deck action of `π₁(B, p e)` on the universal cover is
free, the canonical map `G / K → E / K` determined by `e` is injective. -/
private theorem universalCoverOrbitPointMap_injective
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e))) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitPointMap_injective.
    letI := universalCoverDeckMulAction hp e
    Function.Injective
      (CategoryTheory.OrbitCategory.orbitSpacePointMap
        (G := FundamentalGroup B (p e)) (X := E) (K := K) e) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitPointMap_injective.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Cancellation for the transported action supplies freeness at the point in universalCoverOrbitPointMap_injective.
  letI : IsCancelSMul (FundamentalGroup B (p e)) E := universalCoverDeck_isCancelSMul hp e
  intro q₁ q₂ hq
  rcases Quotient.exists_rep q₁ with ⟨γ₁, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨γ₂, rfl⟩
  rw [CategoryTheory.OrbitCategory.orbitSpacePointMap_apply_mk,
    CategoryTheory.OrbitCategory.orbitSpacePointMap_apply_mk] at hq
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hq
  rcases hq with ⟨δ, hδ⟩
  -- Equality of orbit classes lifts to equality of the corresponding deck translates of `e`.
  have hδ' : ((δ : FundamentalGroup B (p e)) • (γ₂⁻¹ • e)) = γ₁⁻¹ • e := by
    simpa using! hδ
  have hδ'' : (((δ : FundamentalGroup B (p e)) * γ₂⁻¹) • e) = γ₁⁻¹ • e := by
    simpa [smul_smul, mul_assoc] using hδ'
  have hcancel : (δ : FundamentalGroup B (p e)) * γ₂⁻¹ = γ₁⁻¹ := by
    apply IsCancelSMul.right_cancel ((δ : FundamentalGroup B (p e)) * γ₂⁻¹) (γ₁⁻¹) e
    exact hδ''
  have hmem : γ₁⁻¹ * γ₂ ∈ (K : Subgroup (FundamentalGroup B (p e))) := by
    have hδeq : (δ : FundamentalGroup B (p e)) = γ₁⁻¹ * γ₂ := by
      calc
        (δ : FundamentalGroup B (p e)) = ((δ : FundamentalGroup B (p e)) * γ₂⁻¹) * γ₂ := by
          simp only [mul_assoc, inv_mul_cancel, mul_one]
        _ = γ₁⁻¹ * γ₂ := by rw [hcancel]
    simpa [hδeq] using δ.2
  exact QuotientGroup.eq.mpr hmem

/-- Every point of the universal-cover fiber over `p e` is obtained
from `e` by the deck action of some element of `π₁(B, p e)`. -/
private theorem universalCoverDeck_exists_smul_eq_of_mem_fiber
    (hp : IsUniversalCoveringMap p) (e : E) (x : p ⁻¹' {p e}) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_exists_smul_eq_of_mem_fiber.
    letI := universalCoverDeckMulAction hp e
    ∃ γ : FundamentalGroup B (p e), γ • e = x.1 := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_exists_smul_eq_of_mem_fiber.
  letI := universalCoverDeckMulAction hp e
  have hbot :
      ∀ y : p ⁻¹' {p e}, (FundamentalGroup.mapOfEq p y.2).range = ⊥ :=
    hp.mapOfEq_range_eq_bot (p e)
  have hex :
      ∃! h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p), h.left.hom e = x.1 := by
    simpa using
      (IsPathConnectedCoveringMap.existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
        hp.isPathConnectedCoveringMap hp.isPathConnectedCoveringMap (p e) ⟨e, rfl⟩ x).2
        (by rw [hbot ⟨e, rfl⟩, hbot x])
  rcases hex with ⟨h, hh, _⟩
  have hIso : IsIso h := by
    refine
      (IsPathConnectedCoveringMap.coveringSpaceMorphism_isIso_iff_fundamentalGroup_range_eq
        hp.isPathConnectedCoveringMap hp.isPathConnectedCoveringMap (p e) ⟨e, rfl⟩ x h hh).2 ?_
    rw [hbot ⟨e, rfl⟩, hbot x]
  let i : Aut (Over.mk (TopCat.ofHom p)) := Aut.of (asIso h)
  refine ⟨coveringSpaceAutMulEquivFundamentalGroup hp e i, ?_⟩
  simpa [i, universalCoverDeck_smul_def, CategoryTheory.asIso_hom] using! hh

/-- The canonical coset-to-fiber map for the quotient cover `E / K`
is surjective. -/
private theorem universalCoverOrbitFiberPointMap_surjective
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e))) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_surjective.
    letI := universalCoverDeckMulAction hp e
    Function.Surjective (universalCoverOrbitFiberPointMap hp e K) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_surjective.
  letI := universalCoverDeckMulAction hp e
  intro y
  obtain ⟨x, hx⟩ := Quotient.exists_rep y.1
  let x₀ : p ⁻¹' {p e} := ⟨x, by
    have hx' :
        universalCoverOrbitProjection hp e K (Quotient.mk'' x) = p e := by
      calc
        universalCoverOrbitProjection hp e K (Quotient.mk'' x) =
            universalCoverOrbitProjection hp e K y.1 := congrArg
              (universalCoverOrbitProjection hp e K) hx
        _ = p e := y.2
    simpa using! hx'⟩
  rcases universalCoverDeck_exists_smul_eq_of_mem_fiber hp e x₀ with ⟨γ, hγ⟩
  refine ⟨((γ⁻¹ : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ K), ?_⟩
  apply Subtype.ext
  -- write the target orbit point using a representative `γ⁻¹ K`, so the
  -- inverse in `CategoryTheory.OrbitCategory.orbitSpacePointMap` lands on the chosen representative `x`.
  change
    (universalCoverOrbitFiberPointMap hp e K
      ((γ⁻¹ : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ K)).1 = y.1
  calc
    (universalCoverOrbitFiberPointMap hp e K
        ((γ⁻¹ : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ K)).1 =
      Quotient.mk'' (γ • e) := by
        change Quotient.mk'' (((γ⁻¹ : FundamentalGroup B (p e))⁻¹) • e) = Quotient.mk'' (γ • e)
        simpa
    _ = Quotient.mk'' x := by rw [hγ]
    _ = y.1 := hx

/-- The canonical coset-to-fiber map for `E / K` is bijective. -/
private theorem universalCoverOrbitFiberPointMap_bijective
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e))) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_bijective.
    letI := universalCoverDeckMulAction hp e
    Function.Bijective (universalCoverOrbitFiberPointMap hp e K) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_bijective.
  letI := universalCoverDeckMulAction hp e
  refine ⟨?_, universalCoverOrbitFiberPointMap_surjective hp e K⟩
  intro q₁ q₂ hq
  apply universalCoverOrbitPointMap_injective (hp := hp) (e := e) (K := K)
  exact congrArg Subtype.val hq

/-- The orbit-space map induced by an orbit-category morphism commutes with the quotient covering
projections to `B`. -/
-- Proof sketch: on representatives the induced map is given by a deck transformation of the
-- universal cover, so composing with the quotient covering still agrees with the original
-- projection `p : E → B`.
private theorem universalCoverOrbitMap_comm
    (hp : IsUniversalCoveringMap p) (e : E)
    {H K : O(FundamentalGroup B (p e))} (α : H ⟶ K) :
    TopCat.ofHom (universalCoverOrbitMap hp e α) ≫
      TopCat.ofHom (universalCoverOrbitProjection hp e K) =
        TopCat.ofHom (universalCoverOrbitProjection hp e H) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitMap_comm.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitMap_comm.
  letI := universalCoverDeckContinuousConstSMul hp e
  ext q
  refine Quotient.inductionOn' q ?_
  intro x
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep
    ((Subgroup.orbitCategoryHomEvalOne H K α :
      FundamentalGroup B (p e) ⧸ K) : FundamentalGroup B (p e) ⧸ K)
  have hα : α.toFun ((1 : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ H) =
      (γ : FundamentalGroup B (p e) ⧸ K) := by
    -- Rewrite the canonical fixed coset of `α` by the chosen representative `γK`.
    simpa [Subgroup.orbitCategoryHomEvalOne] using hγ.symm
  -- On quotient representatives the orbit-space map acts by `x ↦ γ⁻¹ • x`, and deck
  -- transformations preserve the base projection.
  change
    universalCoverOrbitProjection hp e K
        (universalCoverOrbitMap hp e α (Quotient.mk'' x)) =
      universalCoverOrbitProjection hp e H (Quotient.mk'' x)
  have horbit :
      universalCoverOrbitMap hp e α (Quotient.mk'' x) = Quotient.mk'' (γ⁻¹ • x) := by
    simpa [universalCoverOrbitMap] using!
      CategoryTheory.OrbitCategory.orbitSpaceMap_apply_mk_of_apply_one (α := α) (x := x) hα
  rw [horbit, universalCoverOrbitProjection_mk, universalCoverOrbitProjection_mk]
  exact apply_universalCoverDeck_smul hp e γ⁻¹ x

/-- An orbit-category morphism induces a morphism between the corresponding quotient coverings
over `B`. -/
noncomputable def universalCoverOrbitCoveringHom
    (hp : IsUniversalCoveringMap p) (e : E)
    {H K : O(FundamentalGroup B (p e))} (α : H ⟶ K) :
    universalCoverOrbitCovering hp e H ⟶ universalCoverOrbitCovering hp e K :=
  ObjectProperty.homMk <|
    Over.homMk
      (TopCat.ofHom (universalCoverOrbitMap hp e α))
      (by exact universalCoverOrbitMap_comm hp e α)

/-- Identity arrows in the orbit category induce identity morphisms of the corresponding quotient
coverings. -/
-- Proof sketch: `CategoryTheory.OrbitCategory.orbitSpaceMap (𝟙 H)` is the identity on `E / H`,
-- so the resulting morphism in the over-category is the identity of the quotient covering.
private theorem universalCoverOrbitCoveringHom_id
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : O(FundamentalGroup B (p e))) :
    universalCoverOrbitCoveringHom hp e (𝟙 H) =
      𝟙 (universalCoverOrbitCovering hp e H) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitCoveringHom_id.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitCoveringHom_id.
  letI := universalCoverDeckContinuousConstSMul hp e
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  -- The underlying orbit-space map is the identity on the quotient `E / H`.
  simpa [universalCoverOrbitMap] using!
    congrArg TopCat.ofHom
      (CategoryTheory.OrbitCategory.orbitSpaceMap_id (FundamentalGroup B (p e)) E H)

/-- Composition in the orbit category matches composition of the induced quotient-covering
morphisms over `B`. -/
-- Proof sketch: rewrite functoriality of `CategoryTheory.OrbitCategory.orbitSpaceMap` in the
-- over-category using the commutative-triangle identities for the quotient covering projections.
private theorem universalCoverOrbitCoveringHom_comp
    (hp : IsUniversalCoveringMap p) (e : E)
    {H K L : O(FundamentalGroup B (p e))}
    (α : H ⟶ K) (β : K ⟶ L) :
    universalCoverOrbitCoveringHom hp e (α ≫ β) =
      universalCoverOrbitCoveringHom hp e α ≫
        universalCoverOrbitCoveringHom hp e β := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitCoveringHom_comp.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitCoveringHom_comp.
  letI := universalCoverDeckContinuousConstSMul hp e
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  -- Composition of quotient-covering morphisms is exactly composition of the orbit-space maps.
  simpa [universalCoverOrbitMap] using!
    congrArg TopCat.ofHom
      (CategoryTheory.OrbitCategory.orbitSpaceMap_comp (FundamentalGroup B (p e)) E α β)

/-- The orbit-category functor attached to a universal cover sends `G / H` to the quotient
connected covering `E / H → B`. -/
noncomputable def universalCoverOrbitFunctor
    (hp : IsUniversalCoveringMap p) (e : E) :
    O(FundamentalGroup B (p e)) ⥤ ConnectedCoveringSpace B where
  obj H := universalCoverOrbitCovering hp e H
  map {_ _} α := universalCoverOrbitCoveringHom hp e α
  map_id H := by exact universalCoverOrbitCoveringHom_id hp e H
  map_comp α β := by exact universalCoverOrbitCoveringHom_comp hp e α β

/-- The quotient-covering functor is faithful, because an
orbit-category map is determined by the image of the identity coset and that image is recovered by
evaluating the induced covering map at the canonical orbit point. -/
private theorem universalCoverOrbitFunctor_faithful
    (hp : IsUniversalCoveringMap p) (e : E) :
    (universalCoverOrbitFunctor hp e).Faithful := by
  refine
    { map_injective := ?_ }
  intro H K α β hab
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFunctor_faithful.
  letI := universalCoverDeckMulAction hp e
  have hbase :
      (Subgroup.orbitCategoryHomEvalOne H K α : FundamentalGroup B (p e) ⧸ K) =
        (Subgroup.orbitCategoryHomEvalOne H K β : FundamentalGroup B (p e) ⧸ K) := by
    apply universalCoverOrbitPointMap_injective (hp := hp) (e := e) (K := K)
    have hpoint :
        TopCat.Hom.hom (universalCoverOrbitCoveringHom hp e α).hom.left
            (universalCoverOrbitPoint hp e H) =
          TopCat.Hom.hom (universalCoverOrbitCoveringHom hp e β).hom.left
            (universalCoverOrbitPoint hp e H) := by
      exact congrArg
        (fun f ↦ TopCat.Hom.hom f.hom.left (universalCoverOrbitPoint hp e H))
        hab
    -- Evaluating at the canonical orbit point converts both covering maps into the corresponding
    -- cosets `α(1H)` and `β(1H)` inside `G / K`.
    simpa [universalCoverOrbitCoveringHom, universalCoverOrbitMap, universalCoverOrbitPoint] using!
      hpoint
  have hfixed :
      Subgroup.orbitCategoryHomEvalOne H K α =
        Subgroup.orbitCategoryHomEvalOne H K β := by
    exact Subtype.ext hbase
  -- Reconstruct both orbit-category morphisms from their value on the identity coset.
  calc
    α = Subgroup.orbitCategoryHomOfFixedPoint H K
        (Subgroup.orbitCategoryHomEvalOne H K α) := by
          symm
          exact Subgroup.orbitCategoryHomOfFixedPoint_orbitCategoryHomEvalOne H K α
    _ = Subgroup.orbitCategoryHomOfFixedPoint H K
        (Subgroup.orbitCategoryHomEvalOne H K β) := by
          rw [hfixed]
    _ = β := Subgroup.orbitCategoryHomOfFixedPoint_orbitCategoryHomEvalOne H K β

/-- The point of the universal-cover fiber over `p e` represented by a
deck translate `γ • e`. -/
private noncomputable def universalCoverDeckFiberPoint
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    p ⁻¹' ({p e} : Set B) :=
  ⟨(universalCoverDeckMulAction hp e).smul γ e, apply_universalCoverDeck_smul hp e γ e⟩

/-- A morphism between quotient coverings is determined by the image of
the canonical orbit point, because restriction to the fiber over `p e` is faithful and the source
fiber monodromy action is pretransitive. -/
private theorem universalCoverOrbitCoveringHom_eq_of_eq_at_orbitPoint
    (hp : IsUniversalCoveringMap p) (e : E)
    {H K : O(FundamentalGroup B (p e))}
    (F G : universalCoverOrbitCovering hp e H ⟶ universalCoverOrbitCovering hp e K)
    (hFG :
      TopCat.Hom.hom F.hom.left (universalCoverOrbitPoint hp e H) =
        TopCat.Hom.hom G.hom.left (universalCoverOrbitPoint hp e H)) :
    F = G := by
  let hpH := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e H
  let hpK := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K
  let b0 : B := universalCoverOrbitProjection hp e H (universalCoverOrbitPoint hp e H)
  let x0 : (universalCoverOrbitProjection hp e H) ⁻¹' {b0} :=
    ⟨universalCoverOrbitPoint hp e H, rfl⟩
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitCoveringHom_eq_of_eq_at_orbitPoint.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpH b0
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitCoveringHom_eq_of_eq_at_orbitPoint.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpK b0
  apply ObjectProperty.hom_ext
  apply (IsPathConnectedCoveringMap.coveringSpaceHomToFiber_bijective hpH hpK b0).1
  apply MulActionHom.ext
  intro x
  have hx0 :
      (hpH.coveringSpaceHomToFiber hpK b0 F.hom) x0 =
        (hpH.coveringSpaceHomToFiber hpK b0 G.hom) x0 := by
    apply Subtype.ext
    simpa [x0, b0] using! hFG
  rcases
      (MulAction.isPretransitive_iff_base x0).mp
        (IsPathConnectedCoveringMap.fiberMonodromyMulAction_isPretransitive hpH
          (universalCoverOrbitPoint hp e H)) x with
    ⟨γ, rfl⟩
  -- Compare both fiber maps after moving the chosen basepoint to the target fiber point.
  calc
    (hpH.coveringSpaceHomToFiber hpK b0 F.hom) (γ • x0) =
      γ • (hpH.coveringSpaceHomToFiber hpK b0 F.hom) x0 := by
          exact (hpH.coveringSpaceHomToFiber hpK b0 F.hom).map_smul' γ x0
    _ =
      γ • (hpH.coveringSpaceHomToFiber hpK b0 G.hom) x0 := by
          rw [hx0]
    _ =
      (hpH.coveringSpaceHomToFiber hpK b0 G.hom) (γ • x0) := by
          exact ((hpH.coveringSpaceHomToFiber hpK b0 G.hom).map_smul' γ x0).symm

/-- The fiber permutation induced by a universal-cover deck
transformation commutes with ordinary monodromy on the universal-cover fiber over `p e`. -/
private theorem universalCoverDeckFiberPerm_commutes_with_monodromy
    (hp : IsUniversalCoveringMap p) (e : E)
    (δ γ : FundamentalGroup B (p e)) (x : p ⁻¹' ({p e} : Set B)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberPerm_commutes_with_monodromy.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeckFiberPerm_commutes_with_monodromy.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
        ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm δ) (γ • x) =
      γ •
        IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
          ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm δ) x := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberPerm_commutes_with_monodromy.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeckFiberPerm_commutes_with_monodromy.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  have hcentral :=
    IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm_mem_gSetAut
      hp.isPathConnectedCoveringMap e
      ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm δ)
  rw [Subgroup.mem_centralizer_iff] at hcentral
  have hcomm :=
    hcentral
      ((MulAction.toPermHom (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B))) γ)
      ⟨γ, rfl⟩
  -- Evaluate the centralizer identity at the chosen fiber point `x`.
  have happly :=
    congrArg (fun τ : Equiv.Perm (p ⁻¹' ({p e} : Set B)) ↦ τ x) hcomm
  simpa using happly.symm

/-- Applying the deck transformation corresponding to `δ` to the
represented universal-cover fiber point for `β` gives the represented point for `δ * β`. -/
private theorem universalCoverDeckFiberPerm_apply_representative
    (hp : IsUniversalCoveringMap p) (e : E)
    (δ β : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberPerm_apply_representative.
    letI := universalCoverDeckMulAction hp e
    IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
        ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm δ)
        (universalCoverDeckFiberPoint hp e β) =
      universalCoverDeckFiberPoint hp e (δ * β) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberPerm_apply_representative.
  letI := universalCoverDeckMulAction hp e
  apply Subtype.ext
  -- Both sides evaluate the same composite deck transformation at the basepoint `e`.
  change
    ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm δ *
        (coveringSpaceAutMulEquivFundamentalGroup hp e).symm β) • e =
      ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm (δ * β)) • e
  rw [map_mul]

/-- The deck-group isomorphism carries the deck transformation corresponding to `γ⁻¹` to the explicit fiber automorphism used in the basepoint
comparison. -/
private theorem universalCoverDeck_basepoint_fiberAut_eq_explicit
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_fiberAut_eq_explicit.
    letI := universalCoverDeckMulAction hp e
    let h_regular := IsUniversalCoveringMap.isRegularCoveringMap hp e
    -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in universalCoverDeck_basepoint_fiberAut_eq_explicit.
    letI : (FundamentalGroup.map p e).range.Normal := h_regular.normal_fundamentalGroup_map_range
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_fiberAut_eq_explicit.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    let α : Aut (Over.mk (TopCat.ofHom p)) :=
      (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
    let φ : Aut (Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B))) :=
      (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
        hp.isPathConnectedCoveringMap e).symm
        ((Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
          ((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
            (QuotientGroup.quotientBot.symm γ⁻¹)))
    (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivFiberAut
      hp.isPathConnectedCoveringMap e) α = φ := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_fiberAut_eq_explicit.
  letI := universalCoverDeckMulAction hp e
  let h_regular := IsUniversalCoveringMap.isRegularCoveringMap hp e
  -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in universalCoverDeck_basepoint_fiberAut_eq_explicit.
  letI : (FundamentalGroup.map p e).range.Normal := h_regular.normal_fundamentalGroup_map_range
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_fiberAut_eq_explicit.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let α : Aut (Over.mk (TopCat.ofHom p)) :=
    (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
  have hα : coveringSpaceAutMulEquivFundamentalGroup hp e α = γ⁻¹ := by
    -- The chosen deck transformation is defined as the inverse image of `γ⁻¹`.
    simp [α]
  let φ : Aut (Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B))) :=
    (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
      hp.isPathConnectedCoveringMap e).symm
      ((Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
        ((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
          (QuotientGroup.quotientBot.symm γ⁻¹)))
  -- Normalize the deck automorphism and the explicit model through the quotient and Weyl-group
  -- stages of the deck-group isomorphism.
  apply
    (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
      hp.isPathConnectedCoveringMap e).injective
  have hquot :
      IsRegularCoveringMap.coveringSpaceAutMulEquivQuotientFundamentalGroupRange
          h_regular α =
        (QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
          (QuotientGroup.quotientBot.symm γ⁻¹) := by
    -- Extract the quotient-stage value from the universal-cover equivalence formula.
    rw [IsUniversalCoveringMap.coveringSpaceAutMulEquivFundamentalGroup_apply] at hα
    exact
      (((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).trans
        QuotientGroup.quotientBot).injective hα)
  have hweyl :
      (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange
          hp.isPathConnectedCoveringMap e) α =
        (Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
          (IsRegularCoveringMap.coveringSpaceAutMulEquivQuotientFundamentalGroupRange
            h_regular α) := by
    -- Move from the quotient description of deck automorphisms to the Weyl-group model.
    have htmp :
        IsRegularCoveringMap.coveringSpaceAutMulEquivQuotientFundamentalGroupRange h_regular α =
          Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)
            (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange
              hp.isPathConnectedCoveringMap e α) :=
      IsRegularCoveringMap.coveringSpaceAutMulEquivQuotientFundamentalGroupRange_apply
        h_regular α
    rw [htmp, MulEquiv.symm_apply_apply]
  calc
    (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
        hp.isPathConnectedCoveringMap e)
        ((IsPathConnectedCoveringMap.coveringSpaceAutMulEquivFiberAut
          hp.isPathConnectedCoveringMap e) α) =
      (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange
        hp.isPathConnectedCoveringMap e) α := by
          simp [IsPathConnectedCoveringMap.coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange_apply]
    _ =
      (Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
        ((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
          (QuotientGroup.quotientBot.symm γ⁻¹)) := by
            exact hweyl.trans (by rw [hquot])
    _ =
      (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
        hp.isPathConnectedCoveringMap e) φ := by
          simp [φ]

/-- The deck transformation corresponding to `γ⁻¹` sends the
distinguished universal-cover fiber point to the monodromy translate by `γ`. -/
private theorem quotientStabilizerEquivOfIsPretransitive_basepoint
    {G S : Type u} [Group G] [MulAction G S] [MulAction.IsPretransitive G S]
    (s : S) :
    quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s
        (((1 : G) : G) : G ⧸ MulAction.stabilizer G s) = s := by
  -- The identity coset acts trivially on the chosen basepoint.
  change (1 : G) • s = s
  simp

/-- The chosen basepoint corresponds to the identity coset in the
quotient-stabilizer model. -/
private theorem quotientStabilizerEquivOfIsPretransitive_symm_basepoint
    {G S : Type u} [Group G] [MulAction G S] [MulAction.IsPretransitive G S]
    (s : S) :
    (quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s).symm s =
      (((1 : G) : G) : G ⧸ MulAction.stabilizer G s) := by
  let e := quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s
  -- Injectivity lets us identify the preimage of the basepoint with the identity coset.
  apply e.injective
  simpa [e] using quotientStabilizerEquivOfIsPretransitive_basepoint (G := G) (S := S) s

/-- For a quotient permutation, evaluating the inverse at the identity
coset is equivalent to checking that the forward permutation sends the translated identity coset
back to the identity. -/
private theorem quotient_gset_symm_apply_identity_iff
    {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (σ : gSetAut G (G ⧸ H)) (g : G) :
    σ.1.symm ((((1 : G) : G) : G ⧸ H)) = g • (((1 : G) : G) : G ⧸ H) ↔
      σ.1 (g • (((1 : G) : G) : G ⧸ H)) = (((1 : G) : G) : G ⧸ H) := by
  -- Rewrite inverse evaluation into a forward evaluation at the translated identity coset.
  constructor
  · intro h
    rw [Equiv.symm_apply_eq] at h
    exact h.symm
  · intro h
    rw [Equiv.symm_apply_eq]
    exact h.symm

/-- After identifying the stabilizer with `⊥`, the Weyl-group element
coming from `g⁻¹` should send the identity coset to `gG_s`. -/
private theorem weylGroup_quotientGSet_apply_identity_of_bot
    {G : Type u} [Group G] (g : G) :
    ((weylGroupMulEquivQuotientGSetAut (⊥ : Subgroup G))
        ((Subgroup.weylGroupMulEquivQuotientOfNormal (⊥ : Subgroup G)).symm
          (QuotientGroup.quotientBot.symm g⁻¹))).1
      ((((1 : G) : G) : G ⧸ (⊥ : Subgroup G))) =
        g • (((1 : G) : G) : G ⧸ (⊥ : Subgroup G)) := by
  -- In the literal `⊥` quotient model, the Weyl-group automorphism is just right translation.
  conv_lhs =>
    whnf
    whnf
    whnf
  rw [show g • (((1 : G) : G) : G ⧸ (⊥ : Subgroup G)) =
      (((g * 1 : G) : G) : G ⧸ (⊥ : Subgroup G)) by
    rfl]
  -- One more weak-head normalization exposes the quotient representative `g`.
  conv_lhs =>
    whnf
  simp
  rfl

/-- After identifying the stabilizer with `⊥`, the Weyl-group element
coming from `g⁻¹` should send the identity coset to `gG_s`. -/
private theorem weylGroup_quotientAut_apply_identity_of_stabilizer_eq_bot
    {G S : Type u} [Group G] [MulAction G S] [MulAction.IsPretransitive G S]
    (s : S) (hstab : MulAction.stabilizer G s = ⊥) (g : G) :
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in weylGroup_quotientAut_apply_identity_of_stabilizer_eq_bot.
    letI : (MulAction.stabilizer G s).Normal := hstab ▸ Subgroup.normal_bot
    ((weylGroupMulEquivQuotientAut (MulAction.stabilizer G s))
        ((Subgroup.weylGroupMulEquivQuotientOfNormal (MulAction.stabilizer G s)).symm
          ((QuotientGroup.quotientMulEquivOfEq hstab).symm
            (QuotientGroup.quotientBot.symm g⁻¹)))).asIso.hom.hom
      ((((1 : G) : G) : G ⧸ MulAction.stabilizer G s)) =
        g • (((1 : G) : G) : G ⧸ MulAction.stabilizer G s) := by
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in weylGroup_quotientAut_apply_identity_of_stabilizer_eq_bot.
  letI : (MulAction.stabilizer G s).Normal := hstab ▸ Subgroup.normal_bot
  -- transport to the literal `⊥` quotient model instead of eliminating the
  -- dependent normality witness directly.
  change
    ((weylGroupMulEquivQuotientGSetAut (MulAction.stabilizer G s))
        ((Subgroup.weylGroupMulEquivQuotientOfNormal (MulAction.stabilizer G s)).symm
          ((QuotientGroup.quotientMulEquivOfEq hstab).symm
            (QuotientGroup.quotientBot.symm g⁻¹)))).1
      ((((1 : G) : G) : G ⧸ MulAction.stabilizer G s)) =
        g • (((1 : G) : G) : G ⧸ MulAction.stabilizer G s)
  -- Weak-head normalization exposes the quotient representative `g` of the Weyl element.
  conv_lhs =>
    whnf
    whnf
    whnf
  rw [show g • (((1 : G) : G) : G ⧸ MulAction.stabilizer G s) =
      (((g * 1 : G) : G) : G ⧸ MulAction.stabilizer G s) by
    rfl]
  simp
  rfl

/-- The deck transformation corresponding to `γ⁻¹` sends the
distinguished universal-cover fiber point to the monodromy translate by `γ`. -/
private theorem weylGroup_aut_apply_basepoint_of_stabilizer_eq_bot
    {G S : Type u} [Group G] [MulAction G S] [MulAction.IsPretransitive G S]
    (s : S) (hstab : MulAction.stabilizer G s = ⊥) (g : G) :
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in weylGroup_aut_apply_basepoint_of_stabilizer_eq_bot.
    letI : (MulAction.stabilizer G s).Normal := hstab ▸ Subgroup.normal_bot
    let φ : Aut (Action.ofMulAction G S) :=
      weylGroup_stabilizer_mulEquiv_aut s
        ((Subgroup.weylGroupMulEquivQuotientOfNormal (MulAction.stabilizer G s)).symm
          ((QuotientGroup.quotientMulEquivOfEq hstab).symm
            (QuotientGroup.quotientBot.symm g⁻¹)))
    φ.asIso.hom.hom s = g • s := by
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in weylGroup_aut_apply_basepoint_of_stabilizer_eq_bot.
  letI : (MulAction.stabilizer G s).Normal := hstab ▸ Subgroup.normal_bot
  let φ : Aut (Action.ofMulAction G S) :=
    weylGroup_stabilizer_mulEquiv_aut s
      ((Subgroup.weylGroupMulEquivQuotientOfNormal (MulAction.stabilizer G s)).symm
        ((QuotientGroup.quotientMulEquivOfEq hstab).symm
          (QuotientGroup.quotientBot.symm g⁻¹)))
  let e := quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s
  -- isolate the remaining issue as a pure quotient-automorphism computation
  -- on the identity coset, away from the universal-cover topology.
  rw [weylGroup_stabilizer_mulEquiv_aut_apply]
  change
    e
      (((weylGroupMulEquivQuotientAut (MulAction.stabilizer G s))
            ((Subgroup.weylGroupMulEquivQuotientOfNormal (MulAction.stabilizer G s)).symm
              ((QuotientGroup.quotientMulEquivOfEq hstab).symm
                (QuotientGroup.quotientBot.symm g⁻¹)))).asIso.hom.hom
        (e.symm s)) =
      g • s
  rw [quotientStabilizerEquivOfIsPretransitive_symm_basepoint (G := G) (S := S) s]
  rw [weylGroup_quotientAut_apply_identity_of_stabilizer_eq_bot (G := G) (S := S) s hstab g]
  -- Transport the solved quotient-side computation back to the original transitive action.
  calc
    e (g • (((1 : G) : G) : G ⧸ MulAction.stabilizer G s)) =
        g • e (((1 : G) : G) : G ⧸ MulAction.stabilizer G s) := by
          simpa [e] using
            quotientStabilizerEquivOfIsPretransitive_equivariant
              (G := G) (S := S) s g (((1 : G) : G) : G ⧸ MulAction.stabilizer G s)
    _ = g • s := by
          rw [quotientStabilizerEquivOfIsPretransitive_basepoint (G := G) (S := S) s]

/-- Transporting the normal-subgroup quotient representative from
`R` to `K` along equalities `K = R` and `R = ⊥` agrees with the direct quotient representative
for `K = ⊥`. -/
private theorem weyl_group_quotient_of_eq_bot_cast_eq
    {G : Type u} [Group G] (K R : Subgroup G)
    (hKR : K = R) (hR : R = ⊥) (g : G) :
    -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in weyl_group_quotient_of_eq_bot_cast_eq.
    letI : K.Normal := (hKR.trans hR) ▸ Subgroup.normal_bot
    -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in weyl_group_quotient_of_eq_bot_cast_eq.
    letI : R.Normal := hR ▸ Subgroup.normal_bot
    cast (by simp [hKR, hR])
      ((Subgroup.weylGroupMulEquivQuotientOfNormal R).symm
        ((QuotientGroup.quotientMulEquivOfEq hR).symm
          (QuotientGroup.quotientBot.symm g⁻¹))) =
      ((Subgroup.weylGroupMulEquivQuotientOfNormal K).symm
        ((QuotientGroup.quotientMulEquivOfEq (hKR.trans hR)).symm
          (QuotientGroup.quotientBot.symm g⁻¹))) := by
  -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in weyl_group_quotient_of_eq_bot_cast_eq.
  letI : K.Normal := (hKR.trans hR) ▸ Subgroup.normal_bot
  -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in weyl_group_quotient_of_eq_bot_cast_eq.
  letI : R.Normal := hR ▸ Subgroup.normal_bot
  -- Once both subgroup equalities are specialized to `rfl`, the transported quotient element is
  -- definitionally the direct quotient representative.
  cases hKR
  cases hR
  rfl

/-- The universal-cover fiber action has trivial stabilizer at the
distinguished basepoint. -/
private theorem universalCoverFiberMonodromy_stabilizer_eq_bot
    (hp : IsUniversalCoveringMap p) (e : E) :
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_stabilizer_eq_bot.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
    MulAction.stabilizer (FundamentalGroup B (p e)) x0 = ⊥ := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_stabilizer_eq_bot.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  -- Compare the monodromy stabilizer with the image subgroup, then use universality.
  simpa [x0] using
    (IsPathConnectedCoveringMap.fiberMonodromyMulAction_stabilizer_eq_fundamentalGroupRange
      hp.isPathConnectedCoveringMap e).trans (hp.fundamentalGroup_map_range_eq_bot e)

/-- The explicit inverse fiber-automorphism model sends the
distinguished universal-cover fiber point to the monodromy translate by `γ`. -/
private theorem universalCoverFiberAutEquiv_apply_basepoint
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberAutEquiv_apply_basepoint.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
    let h_regular := IsUniversalCoveringMap.isRegularCoveringMap hp e
    -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in universalCoverFiberAutEquiv_apply_basepoint.
    letI : (FundamentalGroup.map p e).range.Normal := h_regular.normal_fundamentalGroup_map_range
    let φ : Aut (Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B))) :=
      (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
        hp.isPathConnectedCoveringMap e).symm
        ((Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
          ((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
            (QuotientGroup.quotientBot.symm γ⁻¹)))
    φ.asIso.hom.hom x0 = γ • x0 := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberAutEquiv_apply_basepoint.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberAutEquiv_apply_basepoint.
  letI : MulAction.IsPretransitive (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B)) :=
    IsPathConnectedCoveringMap.fiberMonodromyMulAction_isPretransitive
      hp.isPathConnectedCoveringMap e
  let h_regular := IsUniversalCoveringMap.isRegularCoveringMap hp e
  -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in universalCoverFiberAutEquiv_apply_basepoint.
  letI : (FundamentalGroup.map p e).range.Normal := h_regular.normal_fundamentalGroup_map_range
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  let φ : Aut (Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B))) :=
    (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
      hp.isPathConnectedCoveringMap e).symm
      ((Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
        ((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
          (QuotientGroup.quotientBot.symm γ⁻¹)))
  have hstab : MulAction.stabilizer (FundamentalGroup B (p e)) x0 = ⊥ := by
    -- Universality turns the fiber stabilizer into the trivial subgroup.
    simpa [x0] using universalCoverFiberMonodromy_stabilizer_eq_bot hp e
  have hstabRange :
      MulAction.stabilizer (FundamentalGroup B (p e)) x0 = (FundamentalGroup.map p e).range := by
    -- The monodromy stabilizer formula identifies the fiber stabilizer with the image subgroup.
    simpa [x0] using
      IsPathConnectedCoveringMap.fiberMonodromyMulAction_stabilizer_eq_fundamentalGroupRange
        hp.isPathConnectedCoveringMap e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberAutEquiv_apply_basepoint.
  letI : (MulAction.stabilizer (FundamentalGroup B (p e)) x0).Normal := hstab ▸ Subgroup.normal_bot
  have hφ :
      φ =
        (weylGroup_stabilizer_mulEquiv_aut x0)
          ((Subgroup.weylGroupMulEquivQuotientOfNormal
              (MulAction.stabilizer (FundamentalGroup B (p e)) x0)).symm
            ((QuotientGroup.quotientMulEquivOfEq hstab).symm
              (QuotientGroup.quotientBot.symm γ⁻¹))) := by
    -- Rewrite the range-based Weyl element in the universal-cover fiber equivalence into the
    -- stabilizer-based Weyl model used by the generic basepoint computation.
    dsimp [φ, IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange]
    simpa [hstab] using
      congrArg (weylGroup_stabilizer_mulEquiv_aut x0)
        (weyl_group_quotient_of_eq_bot_cast_eq
          (K := MulAction.stabilizer (FundamentalGroup B (p e)) x0)
          (R := (FundamentalGroup.map p e).range)
          hstabRange (hp.fundamentalGroup_map_range_eq_bot e) γ)
  change φ.asIso.hom.hom x0 = γ • x0
  rw [hφ]
  -- The remaining pointwise computation is exactly the generic stabilizer-`⊥` statement.
  exact weylGroup_aut_apply_basepoint_of_stabilizer_eq_bot x0 hstab γ

/-- At the distinguished point of the universal-cover fiber, monodromy by a loop agrees
with the deck permutation corresponding to the inverse loop. -/
private theorem universalCoverDeck_basepoint_fiberPerm_eq_monodromy
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_fiberPerm_eq_monodromy.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_fiberPerm_eq_monodromy.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
    let α : Aut (Over.mk (TopCat.ofHom p)) :=
      (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
    IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e α x0 = γ • x0 := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_fiberPerm_eq_monodromy.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_fiberPerm_eq_monodromy.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let h_regular := IsUniversalCoveringMap.isRegularCoveringMap hp e
  -- Local instance justification (proof-local temporary data): Normality of the indicated subgroup supplies the quotient-group structure used in universalCoverDeck_basepoint_fiberPerm_eq_monodromy.
  letI : (FundamentalGroup.map p e).range.Normal := h_regular.normal_fundamentalGroup_map_range
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  let α : Aut (Over.mk (TopCat.ofHom p)) :=
    (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
  let φ : Aut (Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' ({p e} : Set B))) :=
    (IsPathConnectedCoveringMap.fiberAutMulEquivWeylGroup_fundamentalGroupRange
      hp.isPathConnectedCoveringMap e).symm
      ((Subgroup.weylGroupMulEquivQuotientOfNormal ((FundamentalGroup.map p e).range)).symm
        ((QuotientGroup.quotientMulEquivOfEq (hp.fundamentalGroup_map_range_eq_bot e)).symm
          (QuotientGroup.quotientBot.symm γ⁻¹)))
  -- compute the deck action at the basepoint through the universal-cover
  -- automorphism/fiber-action equivalence, instead of comparing lifts directly.
  have hφ :
      (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivFiberAut
          hp.isPathConnectedCoveringMap e) α = φ := by
    -- Reuse the extracted normalization lemma so the remaining blocker is purely pointwise.
    simpa [h_regular, α, φ] using universalCoverDeck_basepoint_fiberAut_eq_explicit hp e γ
  -- Evaluate the explicit quotient/Weyl-group automorphism at the distinguished fiber point.
  have hbase : φ.asIso.hom.hom x0 = γ • x0 := by
    simpa [h_regular, x0, φ] using universalCoverFiberAutEquiv_apply_basepoint hp e γ
  -- Rewrite the deck permutation into the fiber automorphism identified above.
  change
    ((IsPathConnectedCoveringMap.coveringSpaceAutMulEquivFiberAut
      hp.isPathConnectedCoveringMap e) α).asIso.hom.hom x0 = γ • x0
  rw [hφ]
  exact hbase

/-- After transporting to the ordinary fiber over `p e`, the
categorical action of `γ.toPath⁻¹` agrees with the induced map of the deck transformation
representing `γ⁻¹`. -/
private theorem universalCoverDeck_basepoint_groupoidFiber_compare
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_groupoidFiber_compare.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_compare.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    let hp' := hp.isPathConnectedCoveringMap
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_compare.
    letI : MulAction (FundamentalGroupoid.mk (p e) ⟶ FundamentalGroupoid.mk (p e))
      (hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e))) :=
      CategoryTheory.Functor.IsCovering.fiberTranslationMulAction
        hp'.fundamentalGroupoidMap_isCovering (FundamentalGroupoid.mk (p e))
    let ξ0 : hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e)) :=
      ⟨FundamentalGroupoid.mk e, rfl⟩
    let δ : FundamentalGroupoid.mk (p e) ⟶ FundamentalGroupoid.mk (p e) := γ.toPath
    let α : Aut (Over.mk (TopCat.ofHom p)) :=
      (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
    δ⁻¹ • ξ0 =
      Functor.IsCovering.mapOfCoveringsToFiberFun
        (FundamentalGroupoid.mk (p e))
        (hp'.toFundamentalGroupoidCoveringHom hp' α.asIso.hom)
        ξ0 := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_groupoidFiber_compare.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_compare.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let hp' := hp.isPathConnectedCoveringMap
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_compare.
  letI : MulAction (FundamentalGroupoid.mk (p e) ⟶ FundamentalGroupoid.mk (p e))
      (hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e))) :=
    CategoryTheory.Functor.IsCovering.fiberTranslationMulAction
      hp'.fundamentalGroupoidMap_isCovering (FundamentalGroupoid.mk (p e))
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  let ξ0 : hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e)) :=
    ⟨FundamentalGroupoid.mk e, rfl⟩
  let δ : FundamentalGroupoid.mk (p e) ⟶ FundamentalGroupoid.mk (p e) := γ.toPath
  let α : Aut (Over.mk (TopCat.ofHom p)) :=
    (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
  have hsmul :
      δ⁻¹ • ξ0 =
        CategoryTheory.Functor.IsCovering.fiberTranslationMap
          hp'.fundamentalGroupoidMap_isCovering δ ξ0 := by
    -- Rewrite the categorical vertex-group action as direct fiber translation by `δ`.
    change δ⁻¹ • ξ0 =
      (CategoryTheory.Functor.IsCovering.fiberTranslationFunctor
        hp'.fundamentalGroupoidMap_isCovering).map δ ξ0
    simpa using! CategoryTheory.Functor.vertexGroupAction_smul_eq_map_inv
      (T := CategoryTheory.Functor.IsCovering.fiberTranslationFunctor
        hp'.fundamentalGroupoidMap_isCovering)
      (b := FundamentalGroupoid.mk (p e)) δ⁻¹ ξ0
  have htransport :
      hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (CategoryTheory.Functor.IsCovering.fiberTranslationMap
            hp'.fundamentalGroupoidMap_isCovering δ ξ0) =
        hp'.fiberTranslationMap δ x0 := by
    -- Transport the categorical fiber translation back to the ordinary fiber over `p e`.
    change hp'.fundamentalGroupoidMapFiberEquiv (p e)
        (CategoryTheory.Functor.IsCovering.fiberTranslationMap
          hp'.fundamentalGroupoidMap_isCovering γ.toPath ξ0) =
      hp'.fiberTranslationMap γ.toPath x0
    exact IsPathConnectedCoveringMap.fundamentalGroupoidMapFiberEquiv_fiberTranslation
      hp' (p e) γ ξ0
  apply (hp'.fundamentalGroupoidMapFiberEquiv (p e)).injective
  -- After transporting both sides to the ordinary fiber, Step 1 identifies the remaining point.
  calc
    hp'.fundamentalGroupoidMapFiberEquiv (p e) (δ⁻¹ • ξ0) =
        hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (CategoryTheory.Functor.IsCovering.fiberTranslationMap
            hp'.fundamentalGroupoidMap_isCovering δ ξ0) := by
              exact congrArg (hp'.fundamentalGroupoidMapFiberEquiv (p e)) hsmul
    _ = hp'.fiberTranslationMap δ x0 := htransport
    _ = γ • x0 := by rfl
    _ = IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e α x0 := by
          symm
          simpa [x0, α] using universalCoverDeck_basepoint_fiberPerm_eq_monodromy hp e γ
    _ = IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun (p := p) (p' := p) (p e) α.asIso.hom x0 := by
          rfl
    _ = hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (Functor.IsCovering.mapOfCoveringsToFiberFun
            (FundamentalGroupoid.mk (p e))
            (hp'.toFundamentalGroupoidCoveringHom hp' α.asIso.hom)
            ξ0) := by
          symm
          simpa [x0, α] using! hp.isPathConnectedCoveringMap.fundamentalGroupoidFiberEquiv_deck_smul e α ξ0

/-- Transporting the categorical fiber action of `γ.toPath⁻¹` at the
distinguished groupoid-fiber point recovers the explicit deck-translate representative
`γ⁻¹ • e` in the ordinary fiber over `p e`. -/
private theorem universalCoverDeck_basepoint_groupoidFiber_eq
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_groupoidFiber_eq.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_eq.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    γ • (⟨e, rfl⟩ : p ⁻¹' ({p e} : Set B)) =
      universalCoverDeckFiberPoint hp e γ⁻¹ := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_basepoint_groupoidFiber_eq.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_eq.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let hp' := hp.isPathConnectedCoveringMap
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_basepoint_groupoidFiber_eq.
  letI : MulAction (FundamentalGroupoid.mk (p e) ⟶ FundamentalGroupoid.mk (p e))
      (hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e))) :=
    CategoryTheory.Functor.IsCovering.fiberTranslationMulAction
      hp'.fundamentalGroupoidMap_isCovering (FundamentalGroupoid.mk (p e))
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  let ξ0 : hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e)) :=
    ⟨FundamentalGroupoid.mk e, rfl⟩
  let δ : FundamentalGroupoid.mk (p e) ⟶ FundamentalGroupoid.mk (p e) := γ.toPath
  have hsmul :
      δ⁻¹ • ξ0 =
        CategoryTheory.Functor.IsCovering.fiberTranslationMap
          hp'.fundamentalGroupoidMap_isCovering δ ξ0 := by
    -- Rewrite the categorical vertex-group action as direct fiber translation along `γ.toPath`.
    change δ⁻¹ • ξ0 =
      (CategoryTheory.Functor.IsCovering.fiberTranslationFunctor
        hp'.fundamentalGroupoidMap_isCovering).map δ ξ0
    simpa using! CategoryTheory.Functor.vertexGroupAction_smul_eq_map_inv
      (T := CategoryTheory.Functor.IsCovering.fiberTranslationFunctor
        hp'.fundamentalGroupoidMap_isCovering)
      (b := FundamentalGroupoid.mk (p e)) δ⁻¹ ξ0
  have htransport :
      hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (CategoryTheory.Functor.IsCovering.fiberTranslationMap
            hp'.fundamentalGroupoidMap_isCovering δ ξ0) =
        hp'.fiberTranslationMap δ x0 := by
    -- Transport the categorical fiber translation back to the ordinary fiber over `p e`.
    change hp'.fundamentalGroupoidMapFiberEquiv (p e)
        (CategoryTheory.Functor.IsCovering.fiberTranslationMap
          hp'.fundamentalGroupoidMap_isCovering δ ξ0) =
      hp'.fiberTranslationMap δ x0
    exact IsPathConnectedCoveringMap.fundamentalGroupoidMapFiberEquiv_fiberTranslation
      hp' (p e) γ ξ0
  let α : Aut (Over.mk (TopCat.ofHom p)) :=
    (coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹
  have hdeckMap :
      hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (Functor.IsCovering.mapOfCoveringsToFiberFun
            (FundamentalGroupoid.mk (p e))
            (hp'.toFundamentalGroupoidCoveringHom hp' α.asIso.hom)
            ξ0) =
        universalCoverDeckFiberPoint hp e γ⁻¹ := by
    -- Transport the induced categorical map of the chosen deck transformation back to the
    -- ordinary fiber and then evaluate it at the distinguished basepoint `e`.
    calc
      hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (Functor.IsCovering.mapOfCoveringsToFiberFun
            (FundamentalGroupoid.mk (p e))
            (hp'.toFundamentalGroupoidCoveringHom hp' α.asIso.hom)
            ξ0) =
          IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun
            (p := p) (p' := p) (p e) α.asIso.hom x0 := by
              simpa [hp', x0] using!
                hp.isPathConnectedCoveringMap.fundamentalGroupoidFiberEquiv_deck_smul e α ξ0
      _ = universalCoverDeckFiberPoint hp e γ⁻¹ := by
            apply Subtype.ext
            -- Both sides are the value of the same deck transformation at the basepoint `e`.
            exact (universalCoverDeck_smul_def hp e γ⁻¹ e).symm
  have hdeck :
      hp'.fundamentalGroupoidMapFiberEquiv (p e) (δ⁻¹ • ξ0) =
        universalCoverDeckFiberPoint hp e γ⁻¹ := by
    have hcompare :
        δ⁻¹ • ξ0 =
          Functor.IsCovering.mapOfCoveringsToFiberFun
            (FundamentalGroupoid.mk (p e))
            (hp'.toFundamentalGroupoidCoveringHom hp' α.asIso.hom)
            ξ0 := by
      -- Compare the two categorical points by transporting them to the ordinary fiber over `p e`.
      simpa [hp', ξ0, δ, α] using universalCoverDeck_basepoint_groupoidFiber_compare hp e γ
    -- After the categorical comparison, the transported point is exactly the explicit deck
    -- representative `γ⁻¹ • e`.
    calc
      hp'.fundamentalGroupoidMapFiberEquiv (p e) (δ⁻¹ • ξ0) =
          hp'.fundamentalGroupoidMapFiberEquiv (p e)
            (Functor.IsCovering.mapOfCoveringsToFiberFun
              (FundamentalGroupoid.mk (p e))
              (hp'.toFundamentalGroupoidCoveringHom hp' α.asIso.hom)
              ξ0) := by rw [hcompare]
      _ = universalCoverDeckFiberPoint hp e γ⁻¹ := hdeckMap
  -- compare monodromy with the explicit representative by transporting the
  -- groupoid-fiber action first, instead of unpacking the Weyl-group inverse description.
  calc
    γ • x0 = hp'.fiberTranslationMap γ.toPath x0 := by
      rfl
    _ = hp'.fundamentalGroupoidMapFiberEquiv (p e)
          (CategoryTheory.Functor.IsCovering.fiberTranslationMap
            hp'.fundamentalGroupoidMap_isCovering γ.toPath ξ0) := htransport.symm
    _ = hp'.fundamentalGroupoidMapFiberEquiv (p e) (δ⁻¹ • ξ0) := by
          exact congrArg (hp'.fundamentalGroupoidMapFiberEquiv (p e)) hsmul.symm
    _ = universalCoverDeckFiberPoint hp e γ⁻¹ := hdeck

/-- Monodromy at the distinguished universal-cover fiber point agrees
with the fiber permutation induced by the deck transformation corresponding to `γ⁻¹`. -/
private theorem universalCoverFiberMonodromy_basepoint_eq_deckPerm
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverFiberMonodromy_basepoint_eq_deckPerm.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_basepoint_eq_deckPerm.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    γ • (⟨e, rfl⟩ : p ⁻¹' ({p e} : Set B)) =
      IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
        ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹)
        (⟨e, rfl⟩ : p ⁻¹' ({p e} : Set B)) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverFiberMonodromy_basepoint_eq_deckPerm.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_basepoint_eq_deckPerm.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  have hone : universalCoverDeckFiberPoint hp e (1 : FundamentalGroup B (p e)) = x0 := by
    apply Subtype.ext
    exact one_smul _ _
  -- First identify both sides with the same represented deck translate `γ⁻¹ • e`.
  calc
    γ • x0 = universalCoverDeckFiberPoint hp e γ⁻¹ := by
      simpa [x0] using universalCoverDeck_basepoint_groupoidFiber_eq hp e γ
    _ =
      IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
        ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹) x0 := by
          calc
            universalCoverDeckFiberPoint hp e γ⁻¹ =
              IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
                ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹)
                (universalCoverDeckFiberPoint hp e 1) := by
                  symm
                  simpa using
                    universalCoverDeckFiberPerm_apply_representative hp e γ⁻¹ 1
            _ =
              IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
                ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹) x0 := by
                  rw [hone]

/-- Monodromy at the distinguished universal-cover fiber point agrees
with the inverse-representative deck-translation convention used by the orbit-space point map. -/
private theorem universalCoverFiberMonodromy_basepoint_eq_inverse_orbit_representative
    (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverFiberMonodromy_basepoint_eq_inverse_orbit_representative.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_basepoint_eq_inverse_orbit_representative.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    γ • (⟨e, rfl⟩ : p ⁻¹' ({p e} : Set B)) =
      universalCoverDeckFiberPoint hp e γ⁻¹ := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverFiberMonodromy_basepoint_eq_inverse_orbit_representative.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_basepoint_eq_inverse_orbit_representative.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  have hone : universalCoverDeckFiberPoint hp e (1 : FundamentalGroup B (p e)) = x0 := by
    apply Subtype.ext
    exact one_smul _ _
  -- First identify monodromy at the basepoint with the corresponding deck permutation on the
  -- fiber, then evaluate that permutation on the represented identity point.
  calc
    γ • x0 =
      IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
        ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹) x0 := by
          simpa [x0] using universalCoverFiberMonodromy_basepoint_eq_deckPerm hp e γ
    _ = universalCoverDeckFiberPoint hp e γ⁻¹ := by
          calc
            IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
                ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹) x0 =
              IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
                ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ⁻¹)
                (universalCoverDeckFiberPoint hp e 1) := by
                  rw [hone]
            _ = universalCoverDeckFiberPoint hp e (γ⁻¹ * 1) :=
                universalCoverDeckFiberPerm_apply_representative hp e γ⁻¹ 1
            _ = universalCoverDeckFiberPoint hp e γ⁻¹ := by simp

/-- The represented universal-cover fiber point for the identity loop
is the distinguished basepoint of the fiber. -/
private theorem universalCoverDeckFiberPoint_one
    (hp : IsUniversalCoveringMap p) (e : E) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberPoint_one.
    letI := universalCoverDeckMulAction hp e
    universalCoverDeckFiberPoint hp e (1 : FundamentalGroup B (p e)) =
      (⟨e, rfl⟩ : p ⁻¹' ({p e} : Set B)) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberPoint_one.
  letI := universalCoverDeckMulAction hp e
  apply Subtype.ext
  -- At the identity element, the deck action fixes the chosen basepoint.
  exact one_smul _ _

/-- Monodromy on the universal-cover fiber sends the represented point
for `δ⁻¹` to the represented point for `δ⁻¹ * γ⁻¹`. -/
private theorem universalCoverFiberMonodromy_representative_mul
    (hp : IsUniversalCoveringMap p) (e : E)
    (δ γ : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverFiberMonodromy_representative_mul.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): Path connectedness from hp is required to define monodromy on its fiber.
    letI : PathConnectedSpace E :=
      (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_representative_mul.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
    γ • universalCoverDeckFiberPoint hp e δ⁻¹ =
      universalCoverDeckFiberPoint hp e (δ⁻¹ * γ⁻¹) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverFiberMonodromy_representative_mul.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverFiberMonodromy_representative_mul.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)
  let x0 : p ⁻¹' ({p e} : Set B) := ⟨e, rfl⟩
  let permδ :
      Equiv.Perm (p ⁻¹' ({p e} : Set B)) :=
    IsPathConnectedCoveringMap.coveringSpaceAutFiberPerm (p := p) e
      ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm δ⁻¹)
  have hrep :
      permδ (universalCoverDeckFiberPoint hp e 1) =
        universalCoverDeckFiberPoint hp e δ⁻¹ := by
    simpa [permδ] using universalCoverDeckFiberPerm_apply_representative hp e δ⁻¹ 1
  -- Rewrite the represented point `δ⁻¹ • e` as a deck permutation of the basepoint, commute
  -- that permutation past monodromy, and then evaluate both representatives explicitly.
  calc
    γ • universalCoverDeckFiberPoint hp e δ⁻¹ =
        γ • permδ (universalCoverDeckFiberPoint hp e 1) := by
          rw [hrep.symm]
    _ = permδ (γ • universalCoverDeckFiberPoint hp e 1) := by
          simpa [permδ] using
            (universalCoverDeckFiberPerm_commutes_with_monodromy hp e δ⁻¹ γ
              (universalCoverDeckFiberPoint hp e 1)).symm
    _ = permδ (γ • x0) := by
          rw [universalCoverDeckFiberPoint_one hp e]
    _ = permδ (universalCoverDeckFiberPoint hp e γ⁻¹) := by
          rw [universalCoverFiberMonodromy_basepoint_eq_inverse_orbit_representative hp e γ]
    _ = universalCoverDeckFiberPoint hp e (δ⁻¹ * γ⁻¹) := by
          simpa [permδ] using universalCoverDeckFiberPerm_apply_representative hp e δ⁻¹ γ⁻¹

/-- Restricting the quotient map `E → E / K` to the fiber over
`p e` sends the represented deck point for `β` to the corresponding represented orbit point. -/
private theorem orbitQuotientFiberMap_apply_representative
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e)))
    (β : FundamentalGroup B (p e)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in orbitQuotientFiberMap_apply_representative.
    letI := universalCoverDeckMulAction hp e
    IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun (p e)
        (universalCoverOrbitQuotientMapHom hp e K)
        (universalCoverDeckFiberPoint hp e β) =
      universalCoverOrbitFiberPointMap hp e K ((β⁻¹ : FundamentalGroup B (p e)) :
        FundamentalGroup B (p e) ⧸ K) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in orbitQuotientFiberMap_apply_representative.
  letI := universalCoverDeckMulAction hp e
  -- Both sides are literally the orbit class of the represented deck translate.
  simp [IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun, universalCoverOrbitFiberPointMap,
    universalCoverDeckFiberPoint, CategoryTheory.OrbitCategory.orbitSpacePointMap_apply_mk]
  rfl

/-- The canonical coset-to-fiber map for `E / K` intertwines the
quotient action of `π₁(B, p e)` on `π₁(B, p e) / K` with fiber monodromy on the fiber of the
quotient cover over `p e`. -/
private theorem universalCoverOrbitFiberPointMap_equivariant
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e)))
    (γ : FundamentalGroup B (p e)) (q : FundamentalGroup B (p e) ⧸ K) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_equivariant.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitFiberPointMap_equivariant.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction
      (universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K) (p e)
    universalCoverOrbitFiberPointMap hp e K (γ • q) =
      γ • universalCoverOrbitFiberPointMap hp e K q := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_equivariant.
  letI := universalCoverDeckMulAction hp e
  let hpK := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitFiberPointMap_equivariant.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpK (p e)
  refine Quotient.inductionOn' q ?_
  intro δ
  have hcomm :=
    IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun_comm
      hp.isPathConnectedCoveringMap hpK (p e)
      (universalCoverOrbitQuotientMapHom hp e K) γ
      (universalCoverDeckFiberPoint hp e δ⁻¹)
  -- rewrite the source monodromy term and both target fiber-map terms on the
  -- represented universal-cover points before simplifying the group expression.
  have hsource :
      (IsPathConnectedCoveringMap.fiberMonodromyMulAction hp.isPathConnectedCoveringMap (p e)).smul
        γ (universalCoverDeckFiberPoint hp e δ⁻¹) =
      universalCoverDeckFiberPoint hp e (δ⁻¹ * γ⁻¹) :=
    universalCoverFiberMonodromy_representative_mul hp e δ γ
  rw [hsource] at hcomm
  erw [orbitQuotientFiberMap_apply_representative
        hp e K (δ⁻¹ * γ⁻¹),
      orbitQuotientFiberMap_apply_representative
        hp e K δ⁻¹] at hcomm
  simpa only [mul_inv_rev, inv_inv] using! hcomm

/-- An equivariant bijection from `π₁(B, p e) / K` to the quotient
fiber preserves the stabilizer of every point. -/
private theorem universalCoverOrbitFiberPointMap_stabilizer_eq
    (hp : IsUniversalCoveringMap p) (e : E)
    (K : O(FundamentalGroup B (p e)))
    (q : FundamentalGroup B (p e) ⧸ K) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_stabilizer_eq.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitFiberPointMap_stabilizer_eq.
    letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction
      (universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K) (p e)
    MulAction.stabilizer (FundamentalGroup B (p e))
        (universalCoverOrbitFiberPointMap hp e K q) =
      MulAction.stabilizer (FundamentalGroup B (p e)) q := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFiberPointMap_stabilizer_eq.
  letI := universalCoverDeckMulAction hp e
  let hpK := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitFiberPointMap_stabilizer_eq.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpK (p e)
  have hbij := universalCoverOrbitFiberPointMap_bijective hp e K
  ext γ
  constructor
  · intro hγ
    change γ • q = q
    apply hbij.1
    calc
      universalCoverOrbitFiberPointMap hp e K (γ • q) =
          γ • universalCoverOrbitFiberPointMap hp e K q :=
            universalCoverOrbitFiberPointMap_equivariant hp e K γ q
      _ = universalCoverOrbitFiberPointMap hp e K q := hγ
  · intro hγ
    change γ • universalCoverOrbitFiberPointMap hp e K q =
        universalCoverOrbitFiberPointMap hp e K q
    rw [← universalCoverOrbitFiberPointMap_equivariant hp e K γ q, hγ]

/-- The quotient cover `E / H → B` realizes the subgroup `H` at the
canonical orbit point of `e`. -/
theorem universalCoverOrbitProjection_range_eq_subgroup
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : O(FundamentalGroup B (p e))) :
    (FundamentalGroup.mapOfEq
      (universalCoverOrbitProjection hp e H)
      (x := universalCoverOrbitPoint hp e H) (y := p e) rfl).range = H := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_range_eq_subgroup.
  letI := universalCoverDeckMulAction hp e
  let hpH := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e H
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_range_eq_subgroup.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpH (p e)
  let q0 : FundamentalGroup B (p e) ⧸ H := (1 : FundamentalGroup B (p e))
  let y0 : (universalCoverOrbitProjection hp e H) ⁻¹' ({p e} : Set B) :=
    ⟨universalCoverOrbitPoint hp e H, rfl⟩
  have hy0 :
      universalCoverOrbitFiberPointMap hp e H q0 = y0 := by
    -- The identity coset maps to the canonical orbit point of `e`.
    apply Subtype.ext
    change Quotient.mk'' (((1 : FundamentalGroup B (p e))⁻¹) • e) =
      (Quotient.mk'' e : universalCoverOrbit hp e H)
    simp only [inv_one, one_smul]
  have hmap_eq :
      FundamentalGroup.map (universalCoverOrbitProjection hp e H) (universalCoverOrbitPoint hp e H) =
        FundamentalGroup.mapOfEq
          (universalCoverOrbitProjection hp e H)
          (x := universalCoverOrbitPoint hp e H) (y := p e) rfl := by
    -- The chosen orbit point already lies over `p e`, so the two basepoint conventions coincide.
    exact FundamentalGroup.mapOfEq_rfl (universalCoverOrbitPoint hp e H)
  -- Express the target stabilizer and every subsequent subgroup over the chosen basepoint.
  have hstab :
      (FundamentalGroup.mapOfEq
        (universalCoverOrbitProjection hp e H)
        (x := universalCoverOrbitPoint hp e H) (y := p e) rfl).range =
        MulAction.stabilizer (FundamentalGroup B (p e)) y0 := by
    rw [← hmap_eq]
    symm
    simpa [y0] using!
      IsPathConnectedCoveringMap.fiberMonodromyMulAction_stabilizer_eq_fundamentalGroupRange
        hpH (universalCoverOrbitPoint hp e H)
  calc
    _ = MulAction.stabilizer (FundamentalGroup B (p e)) y0 := hstab
    _ = MulAction.stabilizer (FundamentalGroup B (p e))
          (universalCoverOrbitFiberPointMap hp e H q0) := by
            rw [hy0]
    _ = MulAction.stabilizer (FundamentalGroup B (p e)) q0 := by
          simpa [q0] using universalCoverOrbitFiberPointMap_stabilizer_eq hp e H q0
    _ = (H : Subgroup (FundamentalGroup B (p e))) := by
          exact MulAction.stabilizer_quotient (H : Subgroup (FundamentalGroup B (p e)))

/-- For a universal cover with locally path-connected total space, the fundamental-group map
of the quotient covering `E / H → B` at the orbit class of `e` has range `H`. -/
theorem universalCoverOrbitProjection_map_range
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    (FundamentalGroup.map
      (universalCoverOrbitProjection hp e H) (universalCoverOrbitPoint hp e H)).range = H := by
  rw [FundamentalGroup.mapOfEq_rfl (f := universalCoverOrbitProjection hp e H)
    (universalCoverOrbitPoint hp e H)]
  exact universalCoverOrbitProjection_range_eq_subgroup hp e (OrbitCategory.ofSubgroup H)

/-- Every morphism between quotient coverings comes from a unique
orbit-category morphism. -/
private theorem universalCoverOrbitFunctor_full
    (hp : IsUniversalCoveringMap p) (e : E) :
    (universalCoverOrbitFunctor hp e).Full := by
  refine
    { map_surjective := ?_ }
  intro H K F
  -- Local instance justification (proof-local temporary data): Path connectedness from hp supplies the total-space hypothesis for the covering-morphism and monodromy API.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitFunctor_full.
  letI := universalCoverDeckMulAction hp e
  let hpH := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e H
  let hpK := universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitFunctor_full.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpH (p e)
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitFunctor_full.
  letI := IsPathConnectedCoveringMap.fiberMonodromyMulAction hpK (p e)
  let x0 : (universalCoverOrbitProjection hp e H) ⁻¹' ({p e} : Set B) :=
    ⟨universalCoverOrbitPoint hp e H, rfl⟩
  have hy_mem :
      universalCoverOrbitProjection hp e K
          (TopCat.Hom.hom F.hom.left (universalCoverOrbitPoint hp e H)) = p e := by
    -- Evaluating the commutative triangle at the canonical orbit point keeps the same basepoint.
    have hcomm := congrArg
      (fun f : TopCat.of (universalCoverOrbit hp e H) ⟶ TopCat.of B =>
        f.hom (universalCoverOrbitPoint hp e H))
      (Over.w F.hom)
    exact hcomm
  let y : (universalCoverOrbitProjection hp e K) ⁻¹' ({p e} : Set B) :=
    ⟨TopCat.Hom.hom F.hom.left (universalCoverOrbitPoint hp e H), hy_mem⟩
  obtain ⟨q, hq⟩ := (universalCoverOrbitFiberPointMap_bijective hp e K).2 y
  have hx0_fixed :
      ∀ h : H, ((h : FundamentalGroup B (p e)) • x0) = x0 := by
    intro h
    -- The canonical orbit point corresponds to the identity coset, whose stabilizer is exactly `H`.
    have hh_mem :
        (h : FundamentalGroup B (p e)) ∈
          MulAction.stabilizer (FundamentalGroup B (p e))
            (universalCoverOrbitFiberPointMap hp e H
              ((1 : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ H)) := by
      rw [universalCoverOrbitFiberPointMap_stabilizer_eq hp e H
        ((1 : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ H)]
      change
        (h : FundamentalGroup B (p e)) ∈
          MulAction.stabilizer (FundamentalGroup B (p e))
            ((1 : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ H)
      rw [MulAction.stabilizer_quotient]
      exact h.2
    rw [MulAction.mem_stabilizer_iff] at hh_mem
    have hpoint :
        universalCoverOrbitFiberPointMap hp e H
          ((1 : FundamentalGroup B (p e)) : FundamentalGroup B (p e) ⧸ H) = x0 := by
      apply Subtype.ext
      change Quotient.mk'' (((1 : FundamentalGroup B (p e))⁻¹) • e) =
        (Quotient.mk'' e : universalCoverOrbit hp e H)
      simp only [inv_one, one_smul]
    rwa [hpoint] at hh_mem
  have hy_fixed :
      ∀ h : H, ((h : FundamentalGroup B (p e)) • y) = y := by
    intro h
    -- The induced fiber map of `F` is equivariant, so it preserves the fixed image of the source.
    calc
      (h : FundamentalGroup B (p e)) • y =
          (hpH.coveringSpaceHomToFiber hpK (p e) F.hom) ((h : FundamentalGroup B (p e)) • x0) := by
            symm
            exact (hpH.coveringSpaceHomToFiber hpK (p e) F.hom).map_smul' (h : FundamentalGroup B (p e)) x0
      _ = (hpH.coveringSpaceHomToFiber hpK (p e) F.hom) x0 := by
            rw [hx0_fixed h]
      _ = y := by
            rfl
  have hq_fixed :
      q ∈ MulAction.fixedPoints (H : Subgroup (FundamentalGroup B (p e)))
        (FundamentalGroup B (p e) ⧸ K) := by
    rw [MulAction.mem_fixedPoints]
    intro h
    -- Injectivity of the coset-to-fiber map turns fixedness of `y` into fixedness of `q`.
    apply (universalCoverOrbitFiberPointMap_bijective hp e K).1
    calc
      universalCoverOrbitFiberPointMap hp e K ((h : FundamentalGroup B (p e)) • q) =
          (h : FundamentalGroup B (p e)) • universalCoverOrbitFiberPointMap hp e K q := by
            exact universalCoverOrbitFiberPointMap_equivariant hp e K h q
      _ = (h : FundamentalGroup B (p e)) • y := by rw [hq]
      _ = y := hy_fixed h
      _ = universalCoverOrbitFiberPointMap hp e K q := hq.symm
  let α : H ⟶ K := Subgroup.orbitCategoryHomOfFixedPoint H K ⟨q, hq_fixed⟩
  refine ⟨α, ?_⟩
  apply universalCoverOrbitCoveringHom_eq_of_eq_at_orbitPoint hp e
  -- The covering induced by the fixed coset `q` agrees with `F` at the canonical orbit point.
  have hpoint_eval :
      TopCat.Hom.hom (universalCoverOrbitCoveringHom hp e α).hom.left
          (universalCoverOrbitPoint hp e H) =
        (universalCoverOrbitFiberPointMap hp e K q).1 := by
    -- Evaluating the orbit-category map at the identity coset recovers the chosen fixed coset `q`.
    simpa [α, universalCoverOrbitCoveringHom, universalCoverOrbitMap,
      universalCoverOrbitPoint] using!
      congrArg
        (fun x :
          MulAction.fixedPoints (H : Subgroup (FundamentalGroup B (p e)))
            (FundamentalGroup B (p e) ⧸ K) ↦
              (universalCoverOrbitFiberPointMap hp e K
                (x : FundamentalGroup B (p e) ⧸ K)).1)
        (Subgroup.orbitCategoryHomEvalOne_orbitCategoryHomOfFixedPoint H K
          ⟨q, hq_fixed⟩)
  have hpoint_target :
      (universalCoverOrbitFiberPointMap hp e K q).1 =
        TopCat.Hom.hom F.hom.left (universalCoverOrbitPoint hp e H) := by
    -- The chosen coset `q` was defined from the fiber image of the canonical orbit point.
    simpa [y] using congrArg Subtype.val hq
  exact hpoint_eval.trans hpoint_target

/-- Every connected covering over `B` is isomorphic to the quotient of
the chosen universal cover by the subgroup carried by a fiber point over `p e`. -/
private theorem universalCoverOrbitFunctor_essSurj
    (hp : IsUniversalCoveringMap p) (e : E) :
    (universalCoverOrbitFunctor hp e).EssSurj := by
  refine { mem_essImage := ?_ }
  intro X
  let pX : C(X.obj.left, B) := show C(X.obj.left, B) from X.obj.hom.hom
  have hpX : IsPathConnectedCoveringMap pX := by
    simpa [pX] using ConnectedCoveringSpace.isPathConnectedCoveringMap X
  obtain ⟨x₀, hx₀⟩ := hpX.1 (p e)
  let x₀' : pX ⁻¹' ({p e} : Set B) := ⟨x₀, hx₀⟩
  let K : O(FundamentalGroup B (p e)) := ⟨(FundamentalGroup.mapOfEq pX x₀'.2).range⟩
  let y₀ : (universalCoverOrbitProjection hp e K) ⁻¹' ({p e} : Set B) :=
    ⟨universalCoverOrbitPoint hp e K, rfl⟩
  have hsub :
      (FundamentalGroup.mapOfEq
        (universalCoverOrbitProjection hp e K)
        (x := universalCoverOrbitPoint hp e K) (y := p e) rfl).range ≤
        (FundamentalGroup.mapOfEq pX x₀'.2).range := by
    -- The chosen subgroup is exactly the target image subgroup at `x₀`.
    simpa [K] using! (universalCoverOrbitProjection_range_eq_subgroup hp e K).le
  obtain ⟨h, hh, _⟩ :=
    (IsPathConnectedCoveringMap.existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
      (universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K)
      hpX
      (p e) y₀ x₀').2 hsub
  have hIso : IsIso h := by
    -- Local instance justification (proof-local temporary data): hpX and local path connectedness of B from hp supply the target instance for coveringSpaceMorphism_isIso_iff_fundamentalGroup_range_eq.
    letI : LocallyPathConnectedSpace X.obj.left :=
      @IsPathConnectedCoveringMap.locallyPathConnectedSpace_totalSpace B _ _ _ _
        (hp.locallyPathConnectedSpace_base) hpX
    refine
      (IsPathConnectedCoveringMap.coveringSpaceMorphism_isIso_iff_fundamentalGroup_range_eq
        (universalCoverOrbitProjection_isPathConnectedCoveringMap hp e K)
        hpX
        (p e) y₀ x₀' h hh).2 ?_
    -- after installing local path connectedness on the target total space,
    -- the subgroup-equality criterion applies to the two pointed coverings.
    calc
      (FundamentalGroup.mapOfEq
        (universalCoverOrbitProjection hp e K)
        (x := universalCoverOrbitPoint hp e K) (y := p e) rfl).range = K := by
            exact universalCoverOrbitProjection_range_eq_subgroup hp e K
      _ = (FundamentalGroup.mapOfEq pX x₀'.2).range := rfl
  refine ⟨K, ⟨?_⟩⟩
  -- Package the point-preserving covering isomorphism into the full subcategory of connected
  -- coverings over `B`.
  exact ObjectProperty.isoMk _ <| by
    exact @asIso _ _ _ _ h hIso

/-- A universal covering `p : E → B` with locally path-connected total space and chosen
point `e` induces an equivalence from the orbit category of `π₁(B, p e)` to the category of
connected coverings over `B`, by sending each subgroup `H` to the quotient covering
`E / H → B`. -/
instance universalCoverOrbitFunctor_isEquivalence
    (hp : IsUniversalCoveringMap p) (e : E) :
    Functor.IsEquivalence (universalCoverOrbitFunctor hp e) where
  faithful := by exact universalCoverOrbitFunctor_faithful hp e
  full := by exact universalCoverOrbitFunctor_full hp e
  essSurj := by exact universalCoverOrbitFunctor_essSurj hp e

end IsUniversalCoveringMap
