module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

public import ReasLib.Topology.Covering.DeckAction
public import ReasLib.Topology.LocalHomeomorph
public import ReasLib.Topology.Algebra.Group.SubgroupAction
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Separation.Connected

/-!
# Coverings from subgroup orbits of a universal cover

Let `p : E → B` be a universal covering with locally path-connected total
space. A choice of `e : E` gives a deck action of the fundamental group at
`p e`. For any subgroup `H`, the orbit space `E / H` is path connected and
the projection `p` descends to a covering onto `B`.

An evenly covered path-connected neighborhood for `p` remains evenly covered
for the descended projection. In a local product chart the subgroup acts on
the discrete fiber coordinate, so the new fiber is the quotient of the
original fiber by `H`.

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

/-- The orbit space `E / H` of a universal cover by a subgroup of its deck group.
It carries the quotient topology and inherits local path connectedness from `E`. -/
noncomputable abbrev universalCoverOrbit
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) : Type u :=
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbit.
  letI := universalCoverDeckMulAction hp e
  MulAction.orbitRel.Quotient H E

/-- The orbit quotient of a universal cover is path connected. -/
instance instPathConnectedSpaceUniversalCoverOrbit
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    PathConnectedSpace (universalCoverOrbit hp e H) := by
  -- Local instance justification (proof-local temporary data): Path connectedness from hp is needed to descend it along the quotient projection.
  letI : PathConnectedSpace E := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in instPathConnectedSpaceUniversalCoverOrbit.
  letI := universalCoverDeckMulAction hp e
  change PathConnectedSpace (Quotient (MulAction.orbitRel H E))
  exact Quotient.mk''_surjective.pathConnectedSpace continuous_quotient_mk'

/-- The canonical orbit class of the chosen point `e` in the quotient `E / H`. -/
noncomputable abbrev universalCoverOrbitPoint
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    universalCoverOrbit hp e H :=
  Quotient.mk'' e

/-- The universal covering projection is constant on orbits of any subgroup of the deck group. -/
-- Proof sketch: points in the same orbit differ by a deck transformation of the universal cover,
-- and every deck transformation lies over the identity on the base.
private theorem universalCoverOrbitProjection_eq_of_orbitRel
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {x y : E}
    (hxy :
      -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_eq_of_orbitRel.
      letI := universalCoverDeckMulAction hp e
      MulAction.orbitRel H E x y) :
    p x = p y := by
  -- Local instance justification (proof-local temporary data): The selected deck action determines the subgroup orbit relation in the rewrite.
  letI := universalCoverDeckMulAction hp e
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
  obtain ⟨γ, rfl⟩ := hxy
  exact apply_universalCoverDeck_smul hp e γ y

/-- The quotient covering `E / H → B` attached to a subgroup of the deck group of a universal
cover. -/
noncomputable def universalCoverOrbitProjection
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    C(universalCoverOrbit hp e H, B) :=
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection.
  letI := universalCoverDeckMulAction hp e
  let respectsOrbit : ∀ x y : E, MulAction.orbitRel H E x y → p x = p y := by
    intro x y hxy
    exact universalCoverOrbitProjection_eq_of_orbitRel hp e H hxy
  ⟨fun q ↦ Quotient.liftOn' q p respectsOrbit, continuous_quot_lift respectsOrbit p.continuous⟩

/-- The descended projection sends the orbit class of `x` to `p x`. -/
theorem universalCoverOrbitProjection_mk
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (x : E) :
    universalCoverOrbitProjection hp e H (Quotient.mk'' x) = p x :=
  rfl

/-- For a universal cover with locally path-connected total space, the quotient map
`E → E / H` is a morphism over `B` from the universal cover to the covering associated
to the subgroup `H`. -/
noncomputable def universalCoverOrbitQuotientMapHom
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    Over.mk (TopCat.ofHom p) ⟶
      Over.mk (TopCat.ofHom (universalCoverOrbitProjection hp e H)) :=
  Over.homMk
    (TopCat.ofHom
      (show C(E, universalCoverOrbit hp e H) from
        ⟨Quotient.mk'', continuous_quotient_mk'⟩))
    (by
      -- The orbit projection was defined by descending `p`, so the triangle commutes on
      -- representatives.
      ext x
      exact universalCoverOrbitProjection_mk hp e H x)

/-- The raw quotient map `E → E / H` coming from the subgroup deck
action is itself a path-connected covering map. -/
private theorem universalCoverOrbitQuotientMap_isPathConnectedCoveringMap
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    IsPathConnectedCoveringMap (Quotient.mk'' : E → universalCoverOrbit hp e H) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitQuotientMap_isPathConnectedCoveringMap.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitQuotientMap_isPathConnectedCoveringMap.
  letI : ContinuousConstSMul (FundamentalGroup B (p e)) E :=
    universalCoverDeckContinuousConstSMul hp e
  -- Local instance justification (proof-local temporary data): Cancellation for the transported action supplies freeness at the point in universalCoverOrbitQuotientMap_isPathConnectedCoveringMap.
  letI : IsCancelSMul (FundamentalGroup B (p e)) E := universalCoverDeck_isCancelSMul hp e
  let q : E → universalCoverOrbit hp e H := Quotient.mk''
  have hcoverOn :
      IsCoveringMapOn q (q '' {x | MulAction.stabilizer H x = ⊥}) :=
    Topology.IsQuotientMap.isCoveringMapOn_of_smul_disjoint
      (f := q) (G := H)
      (hf := (isQuotientMap_quotient_mk' : Topology.IsQuotientMap q))
      (hfG := fun {e₁ e₂} ↦ (Quotient.eq'' :
        q e₁ = q e₂ ↔ e₁ ∈ MulAction.orbit H e₂))
      (disjoint := fun x ↦ by
        -- The already-proved disjoint-translate neighborhood for the full deck action restricts
        -- to the subgroup action and gives the sheet-level disjointness required by the quotient
        -- covering criterion.
        rcases universalCoverDeck_exists_nhds_disjoint_image hp e x with ⟨U, hU, hUdisj⟩
        refine ⟨U, hU, ?_⟩
        intro γ hγ
        by_contra hfix
        exact hγ.ne_empty <|
          Set.disjoint_iff_inter_eq_empty.mp (hUdisj (γ : FundamentalGroup B (p e)) hfix))
  have hfree : {x : E | MulAction.stabilizer H x = ⊥} = Set.univ := by
    ext x
    simp
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  have hcover : IsCoveringMap q := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    simpa [hfree, hsurj.range_eq] using hcoverOn
  -- Once the quotient map is known to be a covering map, local path connectedness of the orbit
  -- space upgrades it to the `IsPathConnectedCoveringMap` predicate.
  exact IsCoveringMap.isPathConnectedCoveringMap hcover hsurj

/-- Factoring the universal covering projection through the subgroup
quotient shows that `E / H → B` is a local homeomorphism. -/
private theorem universalCoverOrbitProjection_isLocalHomeomorph
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    IsLocalHomeomorph (universalCoverOrbitProjection hp e H) := by
  let q : E → universalCoverOrbit hp e H := Quotient.mk''
  have hcomp : universalCoverOrbitProjection hp e H ∘ q = p := by
    funext x
    rfl
  have hqCover : IsCoveringMap q :=
    IsPathConnectedCoveringMap.isCoveringMap
      (universalCoverOrbitQuotientMap_isPathConnectedCoveringMap hp e H)
  have hq :
      IsLocalHomeomorph q :=
    hqCover.isLocalHomeomorph
  have hcompLocal :
      IsLocalHomeomorph (universalCoverOrbitProjection hp e H ∘ q) := by
    simpa [hcomp] using
      (IsPathConnectedCoveringMap.isCoveringMap hp.isPathConnectedCoveringMap).isLocalHomeomorph
  have hbarOn :
      IsLocalHomeomorphOn (universalCoverOrbitProjection hp e H) (q '' Set.univ) :=
    hcompLocal.isLocalHomeomorphOn.of_comp_right hq.isLocalHomeomorphOn
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  simpa [q, Quotient.mk''_surjective.range_eq] using hbarOn

/-- The quotient projection `E / H → B` is surjective because it still
hits every basepoint represented by the universal cover. -/
private theorem universalCoverOrbitProjection_surjective
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    Function.Surjective (universalCoverOrbitProjection hp e H) := by
  intro b
  rcases hp.surjective b with ⟨x, rfl⟩
  -- The quotient class of a chosen lift of `b` still projects to `b`.
  exact ⟨Quotient.mk'' x, rfl⟩

/-- The fibers of the orbit-cover projection are discrete, since the
projection is already known to be a local homeomorphism. -/
private theorem universalCoverOrbitProjection_discreteTopology_fiber
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (z : B) :
    DiscreteTopology ((universalCoverOrbitProjection hp e H) ⁻¹' ({z} : Set B)) := by
  -- Once the quotient projection is a local homeomorphism, discreteness of each fiber is
  -- immediate from the general local-homeomorphism fiber lemma above.
  exact
    IsLocalHomeomorph.discreteTopology_fiber
      (r := universalCoverOrbitProjection hp e H)
      (universalCoverOrbitProjection_isLocalHomeomorph hp e H) z

/-- The subgroup deck action preserves each fiber `p⁻¹ {z}`. -/
private theorem universalCoverDeck_smul_mem_fiber
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (z : B)
    (γ : H) (x : p ⁻¹' ({z} : Set B)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_smul_mem_fiber.
    letI := universalCoverDeckMulAction hp e
    p ((γ : FundamentalGroup B (p e)) • x.1) = z := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_smul_mem_fiber.
  letI := universalCoverDeckMulAction hp e
  have hproj := apply_universalCoverDeck_smul hp e γ.1 x.1
  exact hproj.trans x.2

/-- Restricting the deck action of `H` to the fiber `p⁻¹ {z}` gives
the orbit relation used in the quotient-fiber model. -/
private noncomputable abbrev universalCoverDeckFiberMulAction
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (z : B) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberMulAction.
    letI := universalCoverDeckMulAction hp e
    MulAction H (p ⁻¹' ({z} : Set B)) :=
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberMulAction.
  letI := universalCoverDeckMulAction hp e
  { smul := fun γ x ↦
      ⟨(γ : FundamentalGroup B (p e)) • x.1,
        universalCoverDeck_smul_mem_fiber hp e H z γ x⟩
    one_smul := fun x ↦ Subtype.ext (one_smul H x.1)
    mul_smul := fun γ₁ γ₂ x ↦ Subtype.ext (mul_smul γ₁ γ₂ x.1) }

/-- The subgroup deck action preserves each restricted preimage
`p⁻¹ V`. -/
private theorem universalCoverDeck_smul_mem_preimage
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (V : Set B)
    (γ : H) (x : p ⁻¹' V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_smul_mem_preimage.
    letI := universalCoverDeckMulAction hp e
    p ((γ : FundamentalGroup B (p e)) • x.1) ∈ V := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_smul_mem_preimage.
  letI := universalCoverDeckMulAction hp e
  have hproj := apply_universalCoverDeck_smul hp e γ.1 x.1
  exact hproj ▸ x.2

/-- Restricting the deck action of `H` to `p⁻¹ V` gives the orbit
relation used in the literal preimage of the quotient cover over `V`. -/
private noncomputable abbrev universalCoverDeckPreimageMulAction
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (V : Set B) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckPreimageMulAction.
    letI := universalCoverDeckMulAction hp e
    MulAction H (p ⁻¹' V) :=
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckPreimageMulAction.
  letI := universalCoverDeckMulAction hp e
  { smul := fun γ x ↦
      ⟨(γ : FundamentalGroup B (p e)) • x.1,
        universalCoverDeck_smul_mem_preimage hp e H V γ x⟩
    one_smul := fun x ↦ Subtype.ext (one_smul H x.1)
    mul_smul := fun γ₁ γ₂ x ↦ Subtype.ext (mul_smul γ₁ γ₂ x.1) }

/-- The quotient of the restricted preimage `p⁻¹ V` is homeomorphic
to the actual preimage of `V` under the orbit-cover projection. -/
private noncomputable def universalCoverOrbitProjection_preimageHomeomorph
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_preimageHomeomorph.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_preimageHomeomorph.
    letI := universalCoverDeckPreimageMulAction hp e H V
    (MulAction.orbitRel.Quotient H (p ⁻¹' V)) ≃ₜ
      ((universalCoverOrbitProjection hp e H) ⁻¹' V) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_preimageHomeomorph.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_preimageHomeomorph.
  letI := universalCoverDeckPreimageMulAction hp e H V
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitProjection_preimageHomeomorph.
  letI : ContinuousConstSMul (FundamentalGroup B (p e)) E :=
    universalCoverDeckContinuousConstSMul hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitProjection_preimageHomeomorph.
  letI : ContinuousConstSMul H E :=
    { continuous_const_smul := fun γ ↦
        continuous_const_smul (γ : FundamentalGroup B (p e)) }
  have hVOpen : IsOpen V := hV.2.2.1
  let q : E → universalCoverOrbit hp e H := Quotient.mk''
  let s : Set (universalCoverOrbit hp e H) := (universalCoverOrbitProjection hp e H) ⁻¹' V
  let qV : p ⁻¹' V → s := fun x ↦
    ⟨q x.1, by
      change p x.1 ∈ V
      exact x.2⟩
  have hqV_isQuot : Topology.IsQuotientMap qV := by
    -- Restrict the ambient quotient map `E → E / H` to the open preimage of `V`.
    simpa [qV, q, s] using!
      (MulAction.isOpenQuotientMap_quotientMk (Γ := H) (T := E)).isQuotientMap
        |>.restrictPreimage_isOpen
          ((hVOpen.preimage (universalCoverOrbitProjection hp e H).continuous))
  have hrel :
      ∀ x y : p ⁻¹' V,
        MulAction.orbitRel H (p ⁻¹' V) x y ↔ Setoid.ker qV x y := by
    intro x y
    constructor
    · intro hxy
      apply Subtype.ext
      rw [Quotient.eq'']
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
      rcases hxy with ⟨γ, hγ⟩
      exact ⟨γ, by simpa using! congrArg Subtype.val hγ⟩
    · intro hxy
      change qV x = qV y at hxy
      have hval :
          (Quotient.mk'' x.1 : universalCoverOrbit hp e H) = Quotient.mk'' y.1 := by
        simpa [qV] using congrArg Subtype.val hxy
      rw [Quotient.eq''] at hval
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      rcases hval with ⟨γ, hγ⟩
      exact ⟨γ, Subtype.ext hγ⟩
  have hrelEq :
      MulAction.orbitRel H (p ⁻¹' V) = Setoid.ker qV := by
    ext x y
    exact hrel x y
  -- Identify the quotient by the orbit relation with the restricted codomain via the universal
  -- property of quotient maps.
  let qVMap : C(p ⁻¹' V, s) := ⟨qV, hqV_isQuot.continuous⟩
  have hker :
      Setoid.ker qVMap = MulAction.orbitRel H (p ⁻¹' V) := by
    simpa [qVMap] using hrelEq.symm
  show Quotient (MulAction.orbitRel H (p ⁻¹' V)) ≃ₜ s
  have hhomeo : Quotient (Setoid.ker qVMap) ≃ₜ s :=
    Topology.IsQuotientMap.homeomorph (f := qVMap) hqV_isQuot
  exact hker.symm ▸ hhomeo

/-- Quotienting the discrete fiber `p⁻¹ {z}` by `H` gives exactly the
fiber of the descended orbit projection over `z`. -/
private noncomputable def universalCoverOrbitProjection_fiberHomeomorph
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (z : B) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_fiberHomeomorph.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_fiberHomeomorph.
    letI := universalCoverDeckFiberMulAction hp e H z
    (MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B))) ≃ₜ
      ((universalCoverOrbitProjection hp e H) ⁻¹' ({z} : Set B)) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_fiberHomeomorph.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_fiberHomeomorph.
  letI := universalCoverDeckFiberMulAction hp e H z
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverOrbitProjection_fiberHomeomorph.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := (hp.isPathConnectedCoveringMap.2 z).1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_fiberHomeomorph.
  letI : DiscreteTopology (MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B))) := by
    refine discreteTopology_iff_isOpen_singleton.mpr ?_
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    -- The quotient of a discrete fiber is discrete because the orbit of each representative is
    -- open in the source fiber.
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    simpa using (isOpen_discrete (MulAction.orbit H x : Set (p ⁻¹' ({z} : Set B))))
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverOrbitProjection_fiberHomeomorph.
  letI : DiscreteTopology ((universalCoverOrbitProjection hp e H) ⁻¹' ({z} : Set B)) :=
    universalCoverOrbitProjection_discreteTopology_fiber hp e H z
  let toFiber : (MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B))) →
      ((universalCoverOrbitProjection hp e H) ⁻¹' ({z} : Set B)) :=
    fun q ↦
      Quotient.liftOn' q
        (fun x : p ⁻¹' ({z} : Set B) ↦
          ⟨Quotient.mk'' x.1, by
            exact x.2⟩)
        (fun x y hxy ↦ by
          -- Orbit-related points in the fiber define the same orbit point downstairs.
          apply Subtype.ext
          rw [Quotient.eq'']
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy ⊢
          rcases hxy with ⟨γ, hγ⟩
          exact ⟨γ, by simpa using! congrArg Subtype.val hγ⟩)
  have htoFiber_bijective : Function.Bijective toFiber := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ ?_ hq
      intro x y hxy
      apply Quotient.sound
      have hval :
          (Quotient.mk'' x.1 : universalCoverOrbit hp e H) = Quotient.mk'' y.1 := by
        simpa using! congrArg Subtype.val hxy
      rw [Quotient.eq''] at hval
      change MulAction.orbitRel H (p ⁻¹' ({z} : Set B)) x y
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hval
      rcases hval with ⟨γ, hγ⟩
      exact ⟨γ, Subtype.ext hγ⟩
    · intro y
      rcases y with ⟨q, hq⟩
      rcases Quotient.exists_rep q with ⟨x, rfl⟩
      have hx : p x = z := by
        simpa [universalCoverOrbitProjection] using hq
      refine ⟨Quotient.mk'' ⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      rfl
  refine
    { toEquiv := Equiv.ofBijective toFiber htoFiber_bijective
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- In any chosen fundamental-neighborhood chart, the fiber
coordinate of a deck translate is constant across the path-connected base neighborhood. -/
private theorem universalCoverDeck_chart_secondCoord_eq_basepoint
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    [DiscreteTopology (p ⁻¹' ({z} : Set B))]
    (hzV : z ∈ V) (hVPath : IsPathConnected V)
    (T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)))
    (_hT : ∀ x, (T x).1.1 = p x)
    (γ : H) (ξ : p ⁻¹' ({z} : Set B)) (v : V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chart_secondCoord_eq_basepoint.
    letI := universalCoverDeckMulAction hp e
    (T
        ⟨(γ : FundamentalGroup B (p e)) • (T.symm (v, ξ)).1,
          universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (v, ξ))⟩).2 =
      (T
        ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
          universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩).2 := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chart_secondCoord_eq_basepoint.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverDeck_chart_secondCoord_eq_basepoint.
  letI : ContinuousConstSMul (FundamentalGroup B (p e)) E :=
    universalCoverDeckContinuousConstSMul hp e
  let f : V → p ⁻¹' ({z} : Set B) := fun v' ↦
    -- Transport the deck translate through the fixed chart and retain only the fiber coordinate.
    (T
      ⟨(γ : FundamentalGroup B (p e)) • (T.symm (v', ξ)).1,
        universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (v', ξ))⟩).2
  have hf : Continuous f := by
    -- Every ingredient is continuous: the chart inverse, constant deck translation, the chart,
    -- and the fiber-coordinate projection.
    have hpair : Continuous fun v' : V ↦ (v', ξ) :=
      continuous_id.prodMk continuous_const
    have hsymm : Continuous fun v' : V ↦ T.symm (v', ξ) :=
      T.symm.continuous.comp hpair
    have hsmul : Continuous fun v' : V ↦
        (γ : FundamentalGroup B (p e)) • (T.symm (v', ξ)).1 := by
      exact
        (continuous_const_smul (γ : FundamentalGroup B (p e))).comp
          (continuous_subtype_val.comp hsymm)
    have hsmul' : Continuous fun v' : V ↦
        (⟨(γ : FundamentalGroup B (p e)) • (T.symm (v', ξ)).1,
          universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (v', ξ))⟩ : p ⁻¹' V) := by
      exact hsmul.subtype_mk fun v' ↦
        universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (v', ξ))
    have hcoord : Continuous fun x : p ⁻¹' V ↦ (T x).2 :=
      continuous_snd.comp T.continuous
    simpa [f] using! hcoord.comp hsmul'
  -- Local instance justification (proof-local temporary data): The connected chart or its image supplies path connectedness for the discrete-coordinate argument.
  haveI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hVPath
  have hRangePath : IsPathConnected (Set.range f) := by
    -- The image of a path-connected space under a continuous map is path connected.
    simpa [Set.image_univ] using
      (pathConnectedSpace_iff_univ.mp (by infer_instance : PathConnectedSpace V)).image hf
  -- Local instance justification (proof-local temporary data): The connected chart or its image supplies path connectedness for the discrete-coordinate argument.
  haveI : PathConnectedSpace (Set.range f) :=
    isPathConnected_iff_pathConnectedSpace.mp hRangePath
  have hRangeSubsingleton : Subsingleton (Set.range f) :=
    PreconnectedSpace.trivial_of_discrete
  have hEq :
      (⟨f v, ⟨v, rfl⟩⟩ : Set.range f) =
        ⟨f ⟨z, hzV⟩, ⟨⟨z, hzV⟩, rfl⟩⟩ :=
    hRangeSubsingleton.elim _ _
  exact congrArg Subtype.val hEq

/-- In a chosen chart `T : p⁻¹ V ≃ V × p⁻¹ {z}`, the preimage of
the basepoint pair `(z, ξ)` still lies over `z`. -/
private theorem universalCoverDeck_chart_symm_basepoint_mem_fiber
    {z : B} {V : Set B}
    [DiscreteTopology (p ⁻¹' ({z} : Set B))]
    (hzV : z ∈ V)
    (T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)))
    (hT : ∀ x, (T x).1.1 = p x)
    (ξ : p ⁻¹' ({z} : Set B)) :
    p (T.symm (⟨z, hzV⟩, ξ)).1 = z := by
  -- Project the chart inverse back to the base and compare with the chosen first coordinate.
  have hproj :
      ((T (T.symm (⟨z, hzV⟩, ξ))).1 : B) = p (T.symm (⟨z, hzV⟩, ξ)).1 :=
    hT (T.symm (⟨z, hzV⟩, ξ))
  have hpair : T (T.symm (⟨z, hzV⟩, ξ)) = (⟨z, hzV⟩, ξ) :=
    T.apply_symm_apply (⟨z, hzV⟩, ξ)
  calc
    p (T.symm (⟨z, hzV⟩, ξ)).1 = ((T (T.symm (⟨z, hzV⟩, ξ))).1 : B) := hproj.symm
    _ = z := by simpa using congrArg (fun q : V × (p ⁻¹' ({z} : Set B)) ↦ (q.1 : B)) hpair

/-- Transporting the deck action through the basepoint slice of a
chosen chart gives a concrete `H`-action on the reference fiber `p⁻¹ {z}`. -/
private noncomputable abbrev universalCoverDeck_chartFiberMulAction
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartFiberMulAction.
    letI := universalCoverDeckMulAction hp e
    MulAction H (p ⁻¹' ({z} : Set B)) := by
  classical
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartFiberMulAction.
  letI := universalCoverDeckMulAction hp e
  let hdisc : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  let hzV : z ∈ V := hV.2.1
  let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
  let hT : ∀ x, (T x).1.1 = p x := Classical.choose_spec hV.2.2.2.2.2
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartFiberMulAction.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hdisc
  let ρ : H → p ⁻¹' ({z} : Set B) → p ⁻¹' ({z} : Set B) := fun γ ξ ↦
    -- Read off the fiber coordinate of the deck translate of the basepoint slice.
    (T
      ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
        universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩).2
  have hρ_apply :
      ∀ (γ : H) (ξ : p ⁻¹' ({z} : Set B)),
        T
            ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩ =
          (⟨z, hzV⟩, ρ γ ξ) := by
    intro γ ξ
    -- The first coordinate stays at `z` because deck transformations lie over the identity.
    ext
    · have hdeck :
          p ((γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1) =
            p (T.symm (⟨z, hzV⟩, ξ)).1 := by
        have hcomm :=
          congrArg
            (fun f : TopCat.of E ⟶ TopCat.of B => f.hom (T.symm (⟨z, hzV⟩, ξ)).1)
            (Over.w ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ).hom)
        simpa [ContinuousMap.comp_apply, universalCoverDeck_smul_def] using! hcomm
      calc
        ((T
            ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩).1 : B) =
            p ((γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1) := by
              simpa using
                hT
                  ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
                    universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩
        _ = p (T.symm (⟨z, hzV⟩, ξ)).1 := hdeck
        _ = z := universalCoverDeck_chart_symm_basepoint_mem_fiber hzV T hT ξ
    · rfl
  refine
    { smul := fun γ ξ ↦ ρ γ ξ
      one_smul := by
        intro ξ
        -- At the identity element the transported action is the original fiber point.
        change ρ (1 : H) ξ = ξ
        have hpoint :
            (⟨(1 : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V (1 : H)
                (T.symm (⟨z, hzV⟩, ξ))⟩ : p ⁻¹' V) =
              T.symm (⟨z, hzV⟩, ξ) := by
          apply Subtype.ext
          exact one_smul _ _
        simpa only [ρ, Homeomorph.apply_symm_apply] using!
          congrArg (fun w : p ⁻¹' V ↦ (T w).2) hpoint
      mul_smul := by
        intro γ₁ γ₂ ξ
        -- Composition becomes ordinary multiplication after conjugating by the chart slice.
        let x : p ⁻¹' V := T.symm (⟨z, hzV⟩, ξ)
        let y : p ⁻¹' V :=
          ⟨(γ₂ : FundamentalGroup B (p e)) • x.1,
            universalCoverDeck_smul_mem_preimage hp e H V γ₂ x⟩
        have hy : T.symm (⟨z, hzV⟩, (T y).2) = y := by
          apply T.injective
          simpa [ρ, x, y] using (hρ_apply γ₂ ξ).symm
        have hpoint :
            (⟨((γ₁ * γ₂ : H) : FundamentalGroup B (p e)) • x.1,
              universalCoverDeck_smul_mem_preimage hp e H V (γ₁ * γ₂) x⟩ : p ⁻¹' V) =
              ⟨(γ₁ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, (T y).2)).1,
                universalCoverDeck_smul_mem_preimage hp e H V γ₁
                  (T.symm (⟨z, hzV⟩, (T y).2))⟩ := by
          apply Subtype.ext
          rw [hy]
          change (((γ₁ : FundamentalGroup B (p e)) * (γ₂ : FundamentalGroup B (p e))) • x.1) =
            (γ₁ : FundamentalGroup B (p e)) • ((γ₂ : FundamentalGroup B (p e)) • x.1)
          exact mul_smul _ _ _
        calc
          (T
              ⟨((γ₁ * γ₂ : H) : FundamentalGroup B (p e)) • x.1,
                universalCoverDeck_smul_mem_preimage hp e H V (γ₁ * γ₂) x⟩).2 =
              (T
                ⟨(γ₁ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, (T y).2)).1,
                  universalCoverDeck_smul_mem_preimage hp e H V γ₁
                    (T.symm (⟨z, hzV⟩, (T y).2))⟩).2 := by
                  rw [hpoint]
          _ = ρ γ₁ (ρ γ₂ ξ) := rfl }

/-- The transported action on the discrete chart fiber is
continuous in each subgroup variable. -/
private theorem universalCoverDeck_chartFiberContinuousConstSMul
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartFiberContinuousConstSMul.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartFiberContinuousConstSMul.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartFiberContinuousConstSMul.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartFiberContinuousConstSMul.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartFiberContinuousConstSMul.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  refine ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Over a chosen chart, `H` acts trivially on the base coordinate and
by the transported deck action on the fiber coordinate. -/
private theorem universalCoverDeck_chartProduct_one_smul
    (e : E) (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    [MulAction H (p ⁻¹' ({z} : Set B))]
    (x : V × (p ⁻¹' ({z} : Set B))) :
    (x.1, (1 : H) • x.2) = x := by
  -- The chart product action fixes the base coordinate and uses the ordinary identity action on
  -- the fiber coordinate.
  rcases x with ⟨v, ξ⟩
  simp

/-- Multiplication in the chart product action is computed only on the
fiber coordinate. -/
private theorem universalCoverDeck_chartProduct_mul_smul
    (e : E) (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    [MulAction H (p ⁻¹' ({z} : Set B))]
    (γ₁ γ₂ : H) (x : V × (p ⁻¹' ({z} : Set B))) :
    (x.1, ((γ₁ * γ₂ : H) • x.2)) = (x.1, γ₁ • (γ₂ • x.2)) := by
  -- The base coordinate is unchanged, while the fiber coordinate follows the subgroup action law.
  rcases x with ⟨v, ξ⟩
  simp [mul_smul]

/-- On a fundamental-neighborhood chart, the subgroup fixes the base coordinate and acts
on the reference fiber via the transported deck action. -/
private noncomputable abbrev universalCoverDeck_chartProductMulAction
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartProductMulAction.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartProductMulAction.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    MulAction H (V × (p ⁻¹' ({z} : Set B))) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartProductMulAction.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartProductMulAction.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  exact
    { smul := fun γ x ↦ (x.1, γ • x.2)
      one_smul := fun x ↦ by
        -- The product action fixes the base coordinate and applies the identity element on the
        -- fiber.
        rcases x with ⟨v, ξ⟩
        exact Prod.ext rfl (one_smul H ξ)
      mul_smul := fun γ₁ γ₂ x ↦ by
        -- Multiplication acts only in the fiber coordinate of the chart.
        rcases x with ⟨v, ξ⟩
        exact Prod.ext rfl (mul_smul γ₁ γ₂ ξ) }

/-- The product action in the descended chart is continuous because
the base coordinate is fixed and the chart fiber is discrete. -/
private theorem universalCoverDeck_chartProductContinuousConstSMul
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartProductContinuousConstSMul.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartProductContinuousConstSMul.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartProductContinuousConstSMul.
    letI := universalCoverDeck_chartProductMulAction hp e H hV
    ContinuousConstSMul H (V × (p ⁻¹' ({z} : Set B))) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartProductContinuousConstSMul.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartProductContinuousConstSMul.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverDeck_chartProductContinuousConstSMul.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartProductContinuousConstSMul.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  refine ⟨?_⟩
  intro γ
  -- The base coordinate is fixed, so continuity reduces to continuity of the transported fiber
  -- translate.
  have hcont :
      Continuous fun x : V × (p ⁻¹' ({z} : Set B)) ↦ (x.1, γ • x.2) :=
    continuous_fst.prodMk <| (continuous_const_smul γ).comp continuous_snd
  rw [show (fun x : V × (p ⁻¹' ({z} : Set B)) ↦ γ • x) =
      (fun x : V × (p ⁻¹' ({z} : Set B)) ↦ (x.1, γ • x.2)) by
        rfl]
  exact hcont

/-- Once a quotient map `q` is known to identify exactly the classes
of a setoid `r`, the quotient by `r` is homeomorphic to the codomain of `q`. -/
private noncomputable def quotient_homeomorph_of_rel_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : C(X, Y)) (hq : Topology.IsQuotientMap q) (r : Setoid X)
    (hrel : ∀ x y : X, r x y ↔ q x = q y) :
    Quotient r ≃ₜ Y := by
  have hker : Setoid.ker q = r := by
    ext x y
    exact (hrel x y).symm
  -- Repackage the quotient topology through the kernel of `q`.
  exact hker ▸ (Topology.IsQuotientMap.homeomorph (f := q) hq)

/-- On a representative, `quotient_homeomorph_of_rel_iff` evaluates
to the original quotient map. -/
private theorem quotient_homeomorph_of_rel_iff_apply_mk
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : C(X, Y)) (hq : Topology.IsQuotientMap q) (r : Setoid X)
    (hrel : ∀ x y : X, r x y ↔ q x = q y) (x : X) :
    quotient_homeomorph_of_rel_iff q hq r hrel (Quotient.mk'' x) = q x := by
  -- Unfold the quotient homeomorphism and reduce it to the kernel quotient map on
  -- representatives.
  have hker : Setoid.ker q = r := by
    ext a b
    exact (hrel a b).symm
  subst hker
  simp [quotient_homeomorph_of_rel_iff, Topology.IsQuotientMap.homeomorph_apply,
    Setoid.kerLift_mk]

/-- An equivariant homeomorphism between two explicit actions of the
same group on the same space descends to a homeomorphism between the corresponding orbit
quotients. -/
private noncomputable def quotient_homeomorph_of_equivariant_homeomorph
    {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    (sourceAct : MulAction G X) (targetAct : MulAction G Y) (s : X ≃ₜ Y)
    (hs : ∀ (γ : G) (x : X),
      let sourceSmul : G → X → X := fun γ x => by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
        letI := sourceAct
        exact γ • x
      let targetSmul : G → Y → Y := fun γ y => by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
        letI := targetAct
        exact γ • y
      s (sourceSmul γ x) = targetSmul γ (s x)) :
    Quotient (@MulAction.orbitRel G X _ sourceAct) ≃ₜ
      Quotient (@MulAction.orbitRel G Y _ targetAct) := by
  let q : C(X, Quotient (@MulAction.orbitRel G Y _ targetAct)) :=
    ⟨fun x ↦ Quotient.mk'' (s x), continuous_quotient_mk'.comp s.continuous⟩
  have hqTarget :
      Topology.IsQuotientMap
        (show C(Y, Quotient (@MulAction.orbitRel G Y _ targetAct)) from
          ⟨Quotient.mk'', continuous_quotient_mk'⟩) := by
    simpa using!
      (isQuotientMap_quotient_mk' : Topology.IsQuotientMap
        (Quotient.mk'' : Y → Quotient (@MulAction.orbitRel G Y _ targetAct)))
  have hq : Topology.IsQuotientMap q := by
    -- The descended map is the ordinary quotient map composed with the given homeomorphism.
    simpa [q, Function.comp] using! Topology.IsQuotientMap.comp hqTarget s.isQuotientMap
  let sourceSmul : G → X → X := fun γ x => by
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
    letI := sourceAct
    exact γ • x
  let targetSmul : G → Y → Y := fun γ y => by
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
    letI := targetAct
    exact γ • y
  have hrel :
      ∀ x y : X,
        @MulAction.orbitRel G X _ sourceAct x y ↔ q x = q y := by
    intro x y
    constructor
    · intro hxy
      change Quotient.mk'' (s x) = Quotient.mk'' (s y)
      -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
      letI := targetAct
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      have hxy' : ∃ γ : G, sourceSmul γ y = x := by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
        letI := sourceAct
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
        simpa [sourceSmul] using hxy
      rcases hxy' with ⟨γ, hγ⟩
      refine ⟨γ, ?_⟩
      calc
        targetSmul γ (s y) = s (sourceSmul γ y) := by
          symm
          simpa [sourceSmul, targetSmul] using hs γ y
        _ = s x := by rw [hγ]
    · intro hxy
      have hxy' : ∃ γ : G, targetSmul γ (s y) = s x := by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
        letI := targetAct
        rw [show q x = q y ↔ Quotient.mk'' (s x) = Quotient.mk'' (s y) by rfl] at hxy
        rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
        simpa [targetSmul] using hxy
      rcases hxy' with ⟨γ, hγ⟩
      -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph.
      letI := sourceAct
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨γ, ?_⟩
      apply s.injective
      calc
        s (sourceSmul γ y) = targetSmul γ (s y) := by
          simpa [sourceSmul, targetSmul] using hs γ y
        _ = s x := hγ
  -- Package the orbit-relation/kernel comparison into the quotient homeomorphism.
  exact
    quotient_homeomorph_of_rel_iff q hq
      (@MulAction.orbitRel G X _ sourceAct) hrel

/-- On representatives, the descended quotient-conjugacy map sends
`[x]` to `[s x]`. -/
private theorem quotient_homeomorph_of_equivariant_homeomorph_apply_mk
    {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    (sourceAct : MulAction G X) (targetAct : MulAction G Y) (s : X ≃ₜ Y)
    (hs : ∀ (γ : G) (x : X),
      let sourceSmul : G → X → X := fun γ x => by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
        letI := sourceAct
        exact γ • x
      let targetSmul : G → Y → Y := fun γ y => by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
        letI := targetAct
        exact γ • y
      s (sourceSmul γ x) = targetSmul γ (s x))
    (x : X) :
    quotient_homeomorph_of_equivariant_homeomorph sourceAct targetAct s hs
        (Quotient.mk'' x) =
      Quotient.mk'' (s x) := by
  let q : C(X, Quotient (@MulAction.orbitRel G Y _ targetAct)) :=
    ⟨fun x ↦ Quotient.mk'' (s x), continuous_quotient_mk'.comp s.continuous⟩
  have hqTarget :
      Topology.IsQuotientMap
        (show C(Y, Quotient (@MulAction.orbitRel G Y _ targetAct)) from
          ⟨Quotient.mk'', continuous_quotient_mk'⟩) := by
    simpa using!
      (isQuotientMap_quotient_mk' : Topology.IsQuotientMap
        (Quotient.mk'' : Y → Quotient (@MulAction.orbitRel G Y _ targetAct)))
  have hq : Topology.IsQuotientMap q := by
    simpa [q, Function.comp] using! Topology.IsQuotientMap.comp hqTarget s.isQuotientMap
  let sourceSmul : G → X → X := fun γ x => by
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
    letI := sourceAct
    exact γ • x
  let targetSmul : G → Y → Y := fun γ y => by
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
    letI := targetAct
    exact γ • y
  have hrel :
      ∀ x y : X,
        @MulAction.orbitRel G X _ sourceAct x y ↔ q x = q y := by
    intro x y
    constructor
    · intro hxy
      change Quotient.mk'' (s x) = Quotient.mk'' (s y)
      -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
      letI := targetAct
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      have hxy' : ∃ γ : G, sourceSmul γ y = x := by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
        letI := sourceAct
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
        simpa [sourceSmul] using hxy
      rcases hxy' with ⟨γ, hγ⟩
      refine ⟨γ, ?_⟩
      calc
        targetSmul γ (s y) = s (sourceSmul γ y) := by
          symm
          simpa [sourceSmul, targetSmul] using hs γ y
        _ = s x := by rw [hγ]
    · intro hxy
      have hxy' : ∃ γ : G, targetSmul γ (s y) = s x := by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
        letI := targetAct
        rw [show q x = q y ↔ Quotient.mk'' (s x) = Quotient.mk'' (s y) by rfl] at hxy
        rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
        simpa [targetSmul] using hxy
      rcases hxy' with ⟨γ, hγ⟩
      -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in quotient_homeomorph_of_equivariant_homeomorph_apply_mk.
      letI := sourceAct
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨γ, ?_⟩
      apply s.injective
      calc
        s (sourceSmul γ y) = targetSmul γ (s y) := by
          simpa [sourceSmul, targetSmul] using hs γ y
        _ = s x := hγ
  -- Evaluate the packaged quotient homeomorphism on the chosen representative.
  simpa [quotient_homeomorph_of_equivariant_homeomorph, q] using
    quotient_homeomorph_of_rel_iff_apply_mk q hq
      (@MulAction.orbitRel G X _ sourceAct) hrel x

/-- The chosen chart `T : p⁻¹ V ≃ V × p⁻¹ {z}` intertwines the deck
action on `p⁻¹ V` with the product action that is trivial on `V`. -/
private theorem universalCoverDeck_chartHomeomorph_equivariant
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartHomeomorph_equivariant.
    letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
    letI := universalCoverDeck_chartProductMulAction hp e H hV
    let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
    ∀ (γ : H) (x : p ⁻¹' V),
      let sourceSmul : H → p ⁻¹' V → p ⁻¹' V := fun γ x => by
        -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
        letI := universalCoverDeckPreimageMulAction hp e H V
        exact γ • x
      let targetSmul :
          H → V × (p ⁻¹' ({z} : Set B)) → V × (p ⁻¹' ({z} : Set B)) := fun γ x => by
            exact γ • x
      T (sourceSmul γ x) = targetSmul γ (T x) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartHomeomorph_equivariant.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartHomeomorph_equivariant.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  let hzV : z ∈ V := hV.2.1
  let hVPath : IsPathConnected V := hV.2.2.2.1
  let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
  let hT : ∀ x, (T x).1.1 = p x := Classical.choose_spec hV.2.2.2.2.2
  dsimp
  intro γ x
  change
    T
        ⟨(γ : FundamentalGroup B (p e)) • x.1,
          universalCoverDeck_smul_mem_preimage hp e H V γ x⟩ =
      γ • T x
  let xγ : p ⁻¹' V :=
    ⟨(γ : FundamentalGroup B (p e)) • x.1,
      universalCoverDeck_smul_mem_preimage hp e H V γ x⟩
  -- The first chart coordinate stays fixed because every deck transformation preserves `p`.
  have hproj :
      p ((γ : FundamentalGroup B (p e)) • x.1) = p x.1 := by
    have hcomm :=
      congrArg
        (fun f : TopCat.of E ⟶ TopCat.of B => f.hom x.1)
        (Over.w ((coveringSpaceAutMulEquivFundamentalGroup hp e).symm γ).hom)
    simpa [ContinuousMap.comp_apply, universalCoverDeck_smul_def] using! hcomm
  apply Prod.ext
  · apply Subtype.ext
    calc
      (((T xγ).1 : V) : B) = p xγ.1 := by simpa [xγ] using hT xγ
      _ = p x.1 := hproj
      _ = (((T x).1 : V) : B) := by simpa using (hT x).symm
  · let v : V := (T x).1
    let ξ : p ⁻¹' ({z} : Set B) := (T x).2
    have hx : T.symm (v, ξ) = x := by
      simpa [v, ξ] using T.apply_symm_apply (T x)
    have hleft :
        (T xγ).2 =
          (T
            ⟨(γ : FundamentalGroup B (p e)) • (T.symm (v, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (v, ξ))⟩).2 := by
      simpa [xγ, v, ξ, hx]
    have hright :
        (γ • (T x)).2 =
          (T
            ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩).2 := by
      change γ • ξ =
        (T
          ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
            universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩).2
      rfl
    -- The second coordinate is constant across the base neighborhood, so the transported action
    -- is read off from the basepoint slice.
    exact hleft.trans <|
      (universalCoverDeck_chart_secondCoord_eq_basepoint hp e H hzV hVPath T hT γ ξ v).trans
        hright.symm

/-- Quotienting the chosen chart `T : p⁻¹ V ≃ V × p⁻¹ {z}` by the
subgroup action gives a homeomorphism between the two orbit quotients. -/
private noncomputable def universalCoverDeck_chartQuotientHomeomorph
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
    letI := universalCoverDeckPreimageMulAction hp e H V
    -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartQuotientHomeomorph.
    letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
    letI := universalCoverDeck_chartProductMulAction hp e H hV
    (MulAction.orbitRel.Quotient H (p ⁻¹' V)) ≃ₜ
      (MulAction.orbitRel.Quotient H (V × (p ⁻¹' ({z} : Set B)))) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
  letI := universalCoverDeckPreimageMulAction hp e H V
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartQuotientHomeomorph.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverDeck_chartQuotientHomeomorph.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverDeck_chartQuotientHomeomorph.
  letI : ContinuousConstSMul H (V × (p ⁻¹' ({z} : Set B))) :=
    universalCoverDeck_chartProductContinuousConstSMul hp e H hV
  let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
  let hT : ∀ x, (T x).1.1 = p x := Classical.choose_spec hV.2.2.2.2.2
  -- descend the chosen chart directly by quotient-conjugacy instead of
  -- rebuilding the quotient homeomorphism from kernels.
  exact
    quotient_homeomorph_of_equivariant_homeomorph
      (universalCoverDeckPreimageMulAction hp e H V)
      (universalCoverDeck_chartProductMulAction hp e H hV)
      T
      (universalCoverDeck_chartHomeomorph_equivariant hp e H hV)

/-- The descended chart quotient sends the class of `y` to the class of
its chosen chart coordinates. -/
private theorem universalCoverDeck_chartQuotientHomeomorph_apply_mk
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) (y : p ⁻¹' V) :
    let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
    universalCoverDeck_chartQuotientHomeomorph hp e H hV (Quotient.mk'' y) =
      Quotient.mk'' (T y) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartQuotientHomeomorph_apply_mk.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeck_chartQuotientHomeomorph_apply_mk.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph_apply_mk.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverDeck_chartQuotientHomeomorph_apply_mk.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeck_chartQuotientHomeomorph_apply_mk.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverDeck_chartQuotientHomeomorph_apply_mk.
  letI : ContinuousConstSMul H (V × (p ⁻¹' ({z} : Set B))) :=
    universalCoverDeck_chartProductContinuousConstSMul hp e H hV
  let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
  let hT : ∀ x, (T x).1.1 = p x := Classical.choose_spec hV.2.2.2.2.2
  -- Evaluate the quotient-conjugacy homeomorphism on the chosen representative.
  simpa [universalCoverDeck_chartQuotientHomeomorph, T] using
    quotient_homeomorph_of_equivariant_homeomorph_apply_mk
      (universalCoverDeckPreimageMulAction hp e H V)
      (universalCoverDeck_chartProductMulAction hp e H hV)
      T
      (universalCoverDeck_chartHomeomorph_equivariant hp e H hV)
      y

/-- The preimage comparison map sends the class of a restricted lift to
the corresponding literal point in the preimage downstairs. -/
private theorem universalCoverOrbitProjection_preimageHomeomorph_apply_mk
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) (y : p ⁻¹' V) :
    universalCoverOrbitProjection_preimageHomeomorph hp e H hV (Quotient.mk'' y) =
      ⟨Quotient.mk'' y.1, y.2⟩ := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_preimageHomeomorph_apply_mk.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverOrbitProjection_preimageHomeomorph_apply_mk.
  letI := universalCoverDeckPreimageMulAction hp e H V
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitProjection_preimageHomeomorph_apply_mk.
  letI : ContinuousConstSMul (FundamentalGroup B (p e)) E :=
    universalCoverDeckContinuousConstSMul hp e
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in universalCoverOrbitProjection_preimageHomeomorph_apply_mk.
  letI : ContinuousConstSMul H E :=
    { continuous_const_smul := fun γ ↦
        continuous_const_smul (γ : FundamentalGroup B (p e)) }
  let hVOpen : IsOpen V := hV.2.2.1
  let q : E → universalCoverOrbit hp e H := Quotient.mk''
  let s : Set (universalCoverOrbit hp e H) := (universalCoverOrbitProjection hp e H) ⁻¹' V
  let qV : p ⁻¹' V → s := fun x ↦
    ⟨q x.1, by
      change p x.1 ∈ V
      exact x.2⟩
  have hqV_isQuot : Topology.IsQuotientMap qV := by
    simpa [qV, q, s] using!
      (MulAction.isOpenQuotientMap_quotientMk (Γ := H) (T := E)).isQuotientMap
        |>.restrictPreimage_isOpen
          (hVOpen.preimage (universalCoverOrbitProjection hp e H).continuous)
  let qVMap : C(p ⁻¹' V, s) := ⟨qV, hqV_isQuot.continuous⟩
  have hrel :
      ∀ x y : p ⁻¹' V,
        MulAction.orbitRel H (p ⁻¹' V) x y ↔ qVMap x = qVMap y := by
    intro x y
    constructor
    · intro hxy
      apply Subtype.ext
      change (Quotient.mk'' x.1 : universalCoverOrbit hp e H) = Quotient.mk'' y.1
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
      rcases hxy with ⟨γ, hγ⟩
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨γ, by simpa using! congrArg Subtype.val hγ⟩
    · intro hxy
      change qV x = qV y at hxy
      have hval :
          (Quotient.mk'' x.1 : universalCoverOrbit hp e H) = Quotient.mk'' y.1 := by
        simpa [qV] using congrArg Subtype.val hxy
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hval
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      rcases hval with ⟨γ, hγ⟩
      exact ⟨γ, Subtype.ext hγ⟩
  -- Evaluate the quotient-kernel homeomorphism on the chosen representative.
  simpa [universalCoverOrbitProjection_preimageHomeomorph, qVMap, qV, q, s] using!
    quotient_homeomorph_of_rel_iff_apply_mk qVMap hqV_isQuot
      (MulAction.orbitRel H (p ⁻¹' V)) hrel y

/-- The orbit relation for the transported product action is exactly
the kernel of the map `(v, ξ) ↦ (v, [ξ])`. -/
private theorem chart_product_orbitRel_iff_ker
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V)
    (x y : V × (p ⁻¹' ({z} : Set B))) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chart_product_orbitRel_iff_ker.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chart_product_orbitRel_iff_ker.
    letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_orbitRel_iff_ker.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_orbitRel_iff_ker.
    letI := universalCoverDeck_chartProductMulAction hp e H hV
    let q : V × (p ⁻¹' ({z} : Set B)) → V × ((MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B)))) := fun u ↦
      (u.1, Quotient.mk'' u.2)
    MulAction.orbitRel H (V × (p ⁻¹' ({z} : Set B))) x y ↔ Setoid.ker q x y := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chart_product_orbitRel_iff_ker.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chart_product_orbitRel_iff_ker.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_orbitRel_iff_ker.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in chart_product_orbitRel_iff_ker.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_orbitRel_iff_ker.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  let q : V × (p ⁻¹' ({z} : Set B)) → V × ((MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B)))) := fun u ↦
    (u.1, Quotient.mk'' u.2)
  constructor
  · intro hxy
    change q x = q y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
    rcases hxy with ⟨γ, hγ⟩
    rw [← hγ]
    rcases y with ⟨v, ξ⟩
    apply Prod.ext
    · rfl
    · apply Quotient.sound
      show MulAction.orbitRel H (p ⁻¹' ({z} : Set B)) ((γ • (v, ξ)).2) ξ
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨γ, rfl⟩
  · intro hxy
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hbase : x.1 = y.1 := by
      simpa [q] using congrArg Prod.fst hxy
    have hfiber :
        (Quotient.mk'' x.2 : (MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B)))) = Quotient.mk'' y.2 := by
      simpa [q] using congrArg Prod.snd hxy
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hfiber
    rcases hfiber with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rcases x with ⟨vx, ξx⟩
    rcases y with ⟨vy, ξy⟩
    simp only at hbase hγ
    subst hbase
    exact Prod.ext rfl hγ

/-- Because the product action is trivial on `V`, quotienting
`V × p⁻¹ {z}` should split as the product of `V` with the quotient of the fiber action. -/
private noncomputable def chart_product_quotient_homeomorph
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chart_product_quotient_homeomorph.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chart_product_quotient_homeomorph.
    letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_quotient_homeomorph.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_quotient_homeomorph.
    letI := universalCoverDeck_chartProductMulAction hp e H hV
    (MulAction.orbitRel.Quotient H (V × (p ⁻¹' ({z} : Set B)))) ≃ₜ
      V × ((MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B)))) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chart_product_quotient_homeomorph.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chart_product_quotient_homeomorph.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_quotient_homeomorph.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in chart_product_quotient_homeomorph.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_quotient_homeomorph.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  let qProd : C(V × (p ⁻¹' ({z} : Set B)), V × ((MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B))))) :=
    ⟨fun u ↦ (u.1, Quotient.mk'' u.2),
      continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd)⟩
  have hqProd :
      Topology.IsQuotientMap qProd := by
    -- The product quotient is the identity on the base and the orbit quotient on the fiber.
    simpa [qProd] using!
      (IsOpenQuotientMap.id.prodMap
        (MulAction.isOpenQuotientMap_quotientMk
          (Γ := H) (T := p ⁻¹' ({z} : Set B)))).isQuotientMap
  -- Package the already-proved orbit-relation/kernel comparison into the desired homeomorphism.
  exact
    quotient_homeomorph_of_rel_iff qProd hqProd
      (MulAction.orbitRel H (V × (p ⁻¹' ({z} : Set B))))
      (chart_product_orbitRel_iff_ker hp e H hV)

/-- Quotienting the product chart sends the class of `(v, ξ)` to the
pair `(v, [ξ])`. -/
private theorem chart_product_quotient_homeomorph_apply_mk
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V)
    (u : V × (p ⁻¹' ({z} : Set B))) :
    chart_product_quotient_homeomorph hp e H hV (Quotient.mk'' u) =
      (u.1, Quotient.mk'' u.2) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chart_product_quotient_homeomorph_apply_mk.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chart_product_quotient_homeomorph_apply_mk.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_quotient_homeomorph_apply_mk.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in chart_product_quotient_homeomorph_apply_mk.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chart_product_quotient_homeomorph_apply_mk.
  letI := universalCoverDeck_chartProductMulAction hp e H hV
  let qProd : C(V × (p ⁻¹' ({z} : Set B)), V × ((MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B))))) :=
    ⟨fun u ↦ (u.1, Quotient.mk'' u.2),
      continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd)⟩
  have hqProd :
      Topology.IsQuotientMap qProd := by
    simpa [qProd] using!
      (IsOpenQuotientMap.id.prodMap
        (MulAction.isOpenQuotientMap_quotientMk
          (Γ := H) (T := p ⁻¹' ({z} : Set B)))).isQuotientMap
  -- Evaluate the product quotient on the chosen representative.
  simpa [chart_product_quotient_homeomorph, qProd] using
    quotient_homeomorph_of_rel_iff_apply_mk qProd hqProd
      (MulAction.orbitRel H (V × (p ⁻¹' ({z} : Set B))))
      (chart_product_orbitRel_iff_ker hp e H hV) u

/-- Restricting the chosen chart to the basepoint slice gives a
homeomorphism of the reference fiber with itself. -/
private noncomputable def universalCoverDeck_chartFiberSliceHomeomorph
    {z : B} {V : Set B} [DiscreteTopology (p ⁻¹' ({z} : Set B))]
    (hzV : z ∈ V) (T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)))
    (hT : ∀ x, (T x).1.1 = p x) :
    (p ⁻¹' ({z} : Set B)) ≃ₜ (p ⁻¹' ({z} : Set B)) where
  toEquiv :=
    { toFun := fun x ↦
        -- Read off the second coordinate of the chart on the actual fiber point.
        let hx : p x.1 = z := Set.mem_singleton_iff.mp x.2
        (T ⟨x.1, by simpa [hx] using hzV⟩).2
      invFun := fun ξ ↦
        -- Recover the literal fiber point by moving back along the basepoint slice.
        ⟨(T.symm (⟨z, hzV⟩, ξ)).1,
          universalCoverDeck_chart_symm_basepoint_mem_fiber hzV T hT ξ⟩
      left_inv := by
        intro x
        apply Subtype.ext
        let hx : p x.1 = z := Set.mem_singleton_iff.mp x.2
        let xV : p ⁻¹' V := ⟨x.1, by simpa [hx] using hzV⟩
        have hpair : T xV = (⟨z, hzV⟩, (T xV).2) := by
          apply Prod.ext
          · apply Subtype.ext
            calc
              (((T xV).1 : V) : B) = p xV.1 := by simpa using hT xV
              _ = z := by simpa [xV, hx]
          · rfl
        have hsymm : T.symm (⟨z, hzV⟩, (T xV).2) = xV := by
          rw [← hpair]
          exact T.symm_apply_apply xV
        simpa [xV] using congrArg Subtype.val hsymm
      right_inv := by
        intro ξ
        let x : p ⁻¹' V := T.symm (⟨z, hzV⟩, ξ)
        have hxFiber : p x.1 = z :=
          universalCoverDeck_chart_symm_basepoint_mem_fiber hzV T hT ξ
        have hxEq : (⟨x.1, by simpa [hxFiber] using hzV⟩ : p ⁻¹' V) = x := by
          apply Subtype.ext
          rfl
        change (T ⟨x.1, by simpa [hxFiber] using hzV⟩).2 = ξ
        rw [hxEq]
        simpa [x] using congrArg Prod.snd (T.apply_symm_apply (⟨z, hzV⟩, ξ)) }
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The actual restricted deck action on the discrete fiber has
continuous translates. -/
private theorem universalCoverDeckFiberContinuousConstSMul
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) (z : B) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberContinuousConstSMul.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeckFiberContinuousConstSMul.
    letI := universalCoverDeckFiberMulAction hp e H z
    ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeckFiberContinuousConstSMul.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in universalCoverDeckFiberContinuousConstSMul.
  letI := universalCoverDeckFiberMulAction hp e H z
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverDeckFiberContinuousConstSMul.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := (hp.isPathConnectedCoveringMap.2 z).1
  refine ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- The slice homeomorphism of a chosen trivializing chart conjugates
the literal restricted deck action on `p⁻¹ {z}` to the transported chart-fiber action. -/
private theorem universalCoverDeck_chartFiberSliceHomeomorph_equivariant
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hdisc : DiscreteTopology (p ⁻¹' ({z} : Set B))) (hzV : z ∈ V) (hVOpen : IsOpen V)
    (hVPath : IsPathConnected V) (hpreVOpen : IsOpen (p ⁻¹' V))
    (T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)))
    (hT : ∀ x, (T x).1.1 = p x)
    (γ : H) (ξ : p ⁻¹' ({z} : Set B)) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartFiberSliceHomeomorph_equivariant.
    letI := universalCoverDeckMulAction hp e
    let hFundV : IsFundamentalNeighborhood p z V :=
      ⟨hdisc, hzV, hVOpen, hVPath, hpreVOpen, T, hT⟩
    let s : (p ⁻¹' ({z} : Set B)) ≃ₜ (p ⁻¹' ({z} : Set B)) :=
      universalCoverDeck_chartFiberSliceHomeomorph hzV T hT
    s ((universalCoverDeckFiberMulAction hp e H z).smul γ ξ) =
      (T
        ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, s ξ)).1,
          universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, s ξ))⟩).2 := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverDeck_chartFiberSliceHomeomorph_equivariant.
  letI := universalCoverDeckMulAction hp e
  let hFundV : IsFundamentalNeighborhood p z V :=
    ⟨hdisc, hzV, hVOpen, hVPath, hpreVOpen, T, hT⟩
  let s : (p ⁻¹' ({z} : Set B)) ≃ₜ (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberSliceHomeomorph hzV T hT
  -- The slice map sends a literal fiber point to the chart coordinate of that same point, so
  -- after translating the point upstairs it computes exactly the transported chart action.
  have hs : (T.symm (⟨z, hzV⟩, s ξ)).1 = ξ.1 := by
    exact congrArg Subtype.val (s.left_inv ξ)
  let x₁ : p ⁻¹' V :=
    ⟨(γ : FundamentalGroup B (p e)) • ξ.1,
      by
        have hγz :
            p ((γ : FundamentalGroup B (p e)) • ξ.1) = z :=
          universalCoverDeck_smul_mem_fiber hp e H z γ ξ
        simpa [hγz] using hzV⟩
  let x₂ : p ⁻¹' V :=
    ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, s ξ)).1,
      universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, s ξ))⟩
  have hx : x₂ = x₁ := by
    apply Subtype.ext
    simpa [x₁, x₂, hs]
  have hTx : (T x₂).2 = (T x₁).2 := by
    simpa [hx]
  simpa [s, x₁, x₂, universalCoverDeck_chartFiberSliceHomeomorph,
    universalCoverDeckFiberMulAction] using! hTx.symm

/-- The transported chart-fiber action is conjugate to the actual deck
action on the reference fiber, so their orbit quotients are homeomorphic. -/
private noncomputable def chartFiberQuotientHomeomorph
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chartFiberQuotientHomeomorph.
    letI := universalCoverDeckMulAction hp e
    -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chartFiberQuotientHomeomorph.
    letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
    -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chartFiberQuotientHomeomorph.
    letI := universalCoverDeck_chartFiberMulAction hp e H hV
    ((MulAction.orbitRel.Quotient H (p ⁻¹' ({z} : Set B)))) ≃ₜ
      ((universalCoverOrbitProjection hp e H) ⁻¹' ({z} : Set B)) := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in chartFiberQuotientHomeomorph.
  letI := universalCoverDeckMulAction hp e
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in chartFiberQuotientHomeomorph.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hV.1
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chartFiberQuotientHomeomorph.
  letI := universalCoverDeck_chartFiberMulAction hp e H hV
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in chartFiberQuotientHomeomorph.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberContinuousConstSMul hp e H hV
  -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chartFiberQuotientHomeomorph.
  letI := universalCoverDeckFiberMulAction hp e H z
  -- Local instance justification (proof-local temporary data): Continuity of the selected translates supplies the continuous action hypothesis in chartFiberQuotientHomeomorph.
  letI : ContinuousConstSMul H (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeckFiberContinuousConstSMul hp e H z
  let hzV : z ∈ V := hV.2.1
  let hVOpen : IsOpen V := hV.2.2.1
  let hVPath : IsPathConnected V := hV.2.2.2.1
  let hpreVOpen : IsOpen (p ⁻¹' V) := hV.2.2.2.2.1
  let T : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hV.2.2.2.2.2
  let hT : ∀ x, (T x).1.1 = p x := Classical.choose_spec hV.2.2.2.2.2
  let s : (p ⁻¹' ({z} : Set B)) ≃ₜ (p ⁻¹' ({z} : Set B)) :=
    universalCoverDeck_chartFiberSliceHomeomorph hzV T hT
  let hconj :
      Quotient (@MulAction.orbitRel H (p ⁻¹' ({z} : Set B)) _
        (universalCoverDeck_chartFiberMulAction hp e H hV)) ≃ₜ
        Quotient (@MulAction.orbitRel H (p ⁻¹' ({z} : Set B)) _
          (universalCoverDeckFiberMulAction hp e H z)) :=
    quotient_homeomorph_of_equivariant_homeomorph
      (universalCoverDeck_chartFiberMulAction hp e H hV)
      (universalCoverDeckFiberMulAction hp e H z)
      s.symm
      (by
        intro γ ξ
        let sourceSmul : H → p ⁻¹' ({z} : Set B) → p ⁻¹' ({z} : Set B) := fun γ ξ => by
          -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chartFiberQuotientHomeomorph.
          letI := universalCoverDeck_chartFiberMulAction hp e H hV
          exact γ • ξ
        let targetSmul : H → p ⁻¹' ({z} : Set B) → p ⁻¹' ({z} : Set B) := fun γ ξ => by
          -- Local instance justification (proof-local temporary data): The specified action determines the smul notation and orbit setoid in chartFiberQuotientHomeomorph.
          letI := universalCoverDeckFiberMulAction hp e H z
          exact γ • ξ
        -- Apply the proved conjugacy for the slice homeomorphism and invert it.
        apply s.injective
        calc
          s (s.symm (sourceSmul γ ξ)) = sourceSmul γ ξ := s.apply_symm_apply _
          _ = s (targetSmul γ (s.symm ξ)) := by
                symm
                simpa [sourceSmul, targetSmul, s] using!
                  universalCoverDeck_chartFiberSliceHomeomorph_equivariant
                    hp e H hV.1 hzV hVOpen hVPath hpreVOpen T hT γ (s.symm ξ))
  -- First compare the transported chart-fiber quotient with the literal deck-action quotient, and
  -- then identify the latter with the actual fiber of the descended cover.
  exact hconj.trans (universalCoverOrbitProjection_fiberHomeomorph hp e H z)

-- The remaining topological work is to descend one chosen fundamental neighborhood of the
-- universal cover to the subgroup quotient.
/-- Any fundamental neighborhood for the universal cover remains a
fundamental neighborhood for the quotient covering. -/
private theorem universalCoverOrbitProjection_isFundamentalNeighborhood
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) {z : B} {V : Set B}
    (hV : IsFundamentalNeighborhood p z V) :
    IsFundamentalNeighborhood (universalCoverOrbitProjection hp e H) z V := by
  -- Local instance justification (proof-local temporary data): The action selected by hp and e determines the smul notation and ambient orbit setoid in universalCoverOrbitProjection_isFundamentalNeighborhood.
  letI := universalCoverDeckMulAction hp e
  rcases hV with ⟨hdisc, hzV, hVOpen, hVPath, hpreVOpen, T, hT⟩
  -- Local instance justification (proof-local temporary data): The discrete fiber or fiber quotient topology supplies the continuity or openness used in universalCoverOrbitProjection_isFundamentalNeighborhood.
  letI : DiscreteTopology (p ⁻¹' ({z} : Set B)) := hdisc
  have hsecond :
      ∀ (γ : H) (ξ : p ⁻¹' ({z} : Set B)) (v : V),
        (T
            ⟨(γ : FundamentalGroup B (p e)) • (T.symm (v, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (v, ξ))⟩).2 =
          (T
            ⟨(γ : FundamentalGroup B (p e)) • (T.symm (⟨z, hzV⟩, ξ)).1,
              universalCoverDeck_smul_mem_preimage hp e H V γ (T.symm (⟨z, hzV⟩, ξ))⟩).2 := by
    intro γ ξ v
    -- the remaining descent step now uses a proved constancy lemma for the
    -- transported fiber coordinate, so the unresolved work is only the quotient-kernel packaging.
    exact universalCoverDeck_chart_secondCoord_eq_basepoint hp e H hzV hVPath T hT γ ξ v
  let hFundV : IsFundamentalNeighborhood p z V :=
    ⟨hdisc, hzV, hVOpen, hVPath, hpreVOpen, T, hT⟩
  let hPre := universalCoverOrbitProjection_preimageHomeomorph hp e H hFundV
  let hChart := universalCoverDeck_chartQuotientHomeomorph hp e H hFundV
  let hProd := chart_product_quotient_homeomorph hp e H hFundV
  let hFiber := chartFiberQuotientHomeomorph hp e H hFundV
  let Hdesc :
      ((universalCoverOrbitProjection hp e H) ⁻¹' V) ≃ₜ
        V × ((universalCoverOrbitProjection hp e H) ⁻¹' ({z} : Set B)) :=
    hPre.symm.trans <|
      hChart.trans <|
        hProd.trans <|
          Homeomorph.prodCongr (Homeomorph.refl V) hFiber
  refine
    ⟨universalCoverOrbitProjection_discreteTopology_fiber hp e H z, hzV, hVOpen, hVPath,
      hVOpen.preimage (universalCoverOrbitProjection hp e H).continuous, Hdesc, ?_⟩
  intro x
  rcases x with ⟨q, hq⟩
  rcases Quotient.exists_rep q with ⟨y, rfl⟩
  let yV : p ⁻¹' V := ⟨y, by simpa [universalCoverOrbitProjection] using hq⟩
  let T' : p ⁻¹' V ≃ₜ V × (p ⁻¹' ({z} : Set B)) := Classical.choose hFundV.2.2.2.2.2
  let hT' : ∀ x, (T' x).1.1 = p x := Classical.choose_spec hFundV.2.2.2.2.2
  have hPre_apply :
      hPre (Quotient.mk'' yV) = ⟨Quotient.mk'' y, by simpa [universalCoverOrbitProjection] using hq⟩ := by
    simpa [yV] using
      universalCoverOrbitProjection_preimageHomeomorph_apply_mk hp e H hFundV yV
  have hPre_symm :
      hPre.symm ⟨Quotient.mk'' y, by simpa [universalCoverOrbitProjection] using hq⟩ =
        Quotient.mk'' yV := by
    simpa [hPre_apply] using hPre.left_inv (Quotient.mk'' yV)
  have hChart_apply :
      hChart (Quotient.mk'' yV) = Quotient.mk'' (T' yV) := by
    simpa [T'] using universalCoverDeck_chartQuotientHomeomorph_apply_mk hp e H hFundV yV
  have hProd_apply :
      hProd (Quotient.mk'' (T' yV)) = ((T' yV).1, Quotient.mk'' (T' yV).2) := by
    simpa using chart_product_quotient_homeomorph_apply_mk hp e H hFundV (T' yV)
  -- Evaluate the descended chart on a representative and read off the unchanged base coordinate.
  calc
    (((Hdesc ⟨Quotient.mk'' y, by simpa [universalCoverOrbitProjection] using hq⟩).1 : V) : B) =
        (((T' yV).1 : V) : B) := by
          simp [Hdesc, hPre_symm, hChart_apply, hProd_apply]
    _ = p yV.1 := by simpa using hT' yV
    _ = universalCoverOrbitProjection hp e H (Quotient.mk'' y) := rfl

/-- The quotient of a universal cover by any subgroup of the deck group is again a covering space
over the same base. -/
-- Proof sketch: quotient the universal cover by the subgroup action coming from deck
-- transformations, then descend one fundamental neighborhood of the universal cover to the
-- quotient cover.
theorem universalCoverOrbitProjection_isPathConnectedCoveringMap
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    IsPathConnectedCoveringMap (universalCoverOrbitProjection hp e H) := by
  -- abandon the generic right-factor descent. The intended source-faithful
  -- proof is to descend a fixed fundamental neighborhood `V` for `p` directly to the quotient
  -- cover `E / H → B`, using the explicit quotient-fiber identification over `V`.
  refine ⟨universalCoverOrbitProjection_surjective hp e H, ?_⟩
  intro z
  rcases hV : hp.isPathConnectedCoveringMap.2 z with
    ⟨hdisc, V, hzV, hVOpen, hVPath, hpreVOpen, T, hT⟩
  let hFundV : IsFundamentalNeighborhood p z V :=
    ⟨hdisc, hzV, hVOpen, hVPath, hpreVOpen, T, hT⟩
  -- The descended quotient chart over the same `V` witnesses a fundamental neighborhood below.
  exact IsFundamentalNeighborhood.isPathConnectedEvenlyCovered
    (universalCoverOrbitProjection_isFundamentalNeighborhood hp e H hFundV)

/-- The orbit quotient of a path-connected universal cover is path connected. -/
theorem universalCoverOrbit_pathConnectedSpace
    (hp : IsUniversalCoveringMap p) (e : E)
    (H : Subgroup (FundamentalGroup B (p e))) :
    PathConnectedSpace (universalCoverOrbit hp e H) :=
  inferInstance


end IsUniversalCoveringMap
