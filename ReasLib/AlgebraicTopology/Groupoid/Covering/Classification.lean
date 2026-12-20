/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.Groupoid.Covering.Functor
public import ReasLib.AlgebraicTopology.UniversalCover.Existence
import ReasLib.AlgebraicTopology.Groupoid.Covering
import ReasLib.CategoryTheory.Groupoid.Covering.Classification
import ReasLib.Topology.Covering.Classification

/-!
# Classification of connected coverings by fundamental groupoids

For a connected, locally path-connected, semilocally simply connected space,
taking fundamental groupoids gives an equivalence between connected covering
spaces and connected coverings of the base's fundamental groupoid.

The proof compares two models for each subgroup of the fundamental group at a
chosen basepoint. The quotient of the universal cover by that subgroup induces
a groupoid covering with the same vertex-group image as the groupoid orbit
cover at its distinguished point. The orbit models exhaust the connected
groupoid coverings up to isomorphism.
-/

public section

universe u

open CategoryTheory FundamentalGroupoid
open scoped FundamentalGroup

variable {B : Type u} [TopologicalSpace B]

namespace ConnectedCoveringSpace

/-- The fundamental groupoid of the quotient covering `E / H → B` has vertex-group image `H`
at the orbit class of the chosen point of the universal cover. -/
private theorem universal_cover_orbit_mapVertexGroup_range_eq_subgroup
    {E : Type u} [TopologicalSpace E] [LocallyPathConnectedSpace E] {p : C(E, B)}
    (hp : IsUniversalCoveringMap p) (e : E) (H : O(FundamentalGroup B (p e))) :
    let hpH := ((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e).obj H).isPathConnectedCoveringMap
    loopSubgroupToEndSubgroup (FundamentalGroupoid.mk (p e))
      (_root_.CategoryTheory.Functor.mapVertexGroup
        (IsPathConnectedCoveringMap.fundamentalGroupoidMap hpH)
        (FundamentalGroupoid.mk (IsUniversalCoveringMap.universalCoverOrbitPoint hp e H))).range =
        (H : Subgroup (FundamentalGroup B (p e))) := by
  dsimp only
  ext γ
  -- Convert the vertex-group statement back to the ordinary based fundamental-group image.
  exact
    (IsPathConnectedCoveringMap.mem_fundamentalGroup_range_iff_toPath_mem_mapVertexGroup_range
      (hp := ((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e).obj H).isPathConnectedCoveringMap)
      (e := IsUniversalCoveringMap.universalCoverOrbitPoint hp e H)
      (γ := γ)).symm.trans <| by
        -- The based image subgroup of the quotient is the subgroup defining the orbit.
        change γ ∈ (FundamentalGroup.map
          (IsUniversalCoveringMap.universalCoverOrbitProjection hp e H)
          (IsUniversalCoveringMap.universalCoverOrbitPoint hp e H)).range ↔ γ ∈ H
        rw [IsUniversalCoveringMap.universalCoverOrbitProjection_map_range hp e H]
        rfl

/-- Two based coverings have equal transported vertex-group images if their images agree
after conversion to subgroups of `End b`. -/
private theorem transport_mapVertexGroup_range_eq_of_eq_subgroup
    {X Y : ConnectedCovering (FundamentalGroupoid B)} {b : FundamentalGroupoid B}
    (ξ : X.obj.projection.Fiber b) (η : Y.obj.projection.Fiber b)
    (H : Subgroup (End b))
    (hξ : loopSubgroupToEndSubgroup b
      (ξ.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup X.obj.projection ξ.1).range) = H)
    (hη : loopSubgroupToEndSubgroup b
      (η.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup Y.obj.projection η.1).range) = H) :
    ξ.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup X.obj.projection ξ.1).range =
      η.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup Y.obj.projection η.1).range := by
  apply loopSubgroupToEndSubgroup_injective b
  exact hξ.trans hη.symm

/-- The fundamental groupoid of the universal-cover quotient by `H` is isomorphic over the base
to the groupoid orbit cover for `H`. The isomorphism identifies their distinguished fiber points. -/
private noncomputable def universal_cover_orbit_groupoid_covering_iso_orbit_model
    {E : Type u} [TopologicalSpace E] [LocallyPathConnectedSpace E] {p : C(E, B)}
    [CategoryTheory.IsConnected (FundamentalGroupoid B)]
    (hp : IsUniversalCoveringMap p) (e : E) (H : O(End (FundamentalGroupoid.mk (p e)))) :
    fundamentalGroupoidFunctor.obj
        ((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e).obj
          (show O(FundamentalGroup B (p e)) from H)) ≅
      (orbitCategoryToConnectedCovering (FundamentalGroupoid.mk (p e))).obj H := by
  classical
  let X : ConnectedCovering (FundamentalGroupoid B) :=
    fundamentalGroupoidFunctor.obj
      ((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e).obj
        (show O(FundamentalGroup B (p e)) from H))
  let Y : ConnectedCovering (FundamentalGroupoid B) :=
    (orbitCategoryToConnectedCovering (FundamentalGroupoid.mk (p e))).obj H
  let ξ : X.obj.projection.Fiber (FundamentalGroupoid.mk (p e)) :=
    ⟨FundamentalGroupoid.mk
        (IsUniversalCoveringMap.universalCoverOrbitPoint hp e
          (show O(FundamentalGroup B (p e)) from H)),
      rfl⟩
  let η : Y.obj.projection.Fiber (FundamentalGroupoid.mk (p e)) :=
    orbitCategoryToConnectedCovering_basepoint (FundamentalGroupoid.mk (p e)) H
  have hsource :
      loopSubgroupToEndSubgroup (FundamentalGroupoid.mk (p e))
        (_root_.CategoryTheory.Functor.mapVertexGroup X.obj.projection ξ.1).range =
        (H : Subgroup (End (FundamentalGroupoid.mk (p e)))) := by
    -- The quotient-cover model keeps the same subgroup after applying `Π`.
    exact
      universal_cover_orbit_mapVertexGroup_range_eq_subgroup hp e
        (show O(FundamentalGroup B (p e)) from H)
  have htarget :
      loopSubgroupToEndSubgroup (FundamentalGroupoid.mk (p e))
        (η.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup Y.obj.projection η.1).range) =
        (H : Subgroup (End (FundamentalGroupoid.mk (p e)))) := by
    -- The orbit-cover model realizes `H` at the identity coset.
    exact orbitCategoryToConnectedCovering_basepoint_range (FundamentalGroupoid.mk (p e)) H
  have hEq :
      ξ.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup X.obj.projection ξ.1).range =
        η.2 ▸ (_root_.CategoryTheory.Functor.mapVertexGroup Y.obj.projection η.1).range := by
    -- Both classifiers reduce to the same literal subgroup `H`.
    exact
      transport_mapVertexGroup_range_eq_of_eq_subgroup
        (X := X) (Y := Y) ξ η
        (H := (H : Subgroup (End (FundamentalGroupoid.mk (p e)))))
        hsource htarget
  have hX : IsConnected X.obj.left := ConnectedCovering.isConnected X
  have hY : IsPreconnected Y.obj.left := (ConnectedCovering.isConnected Y).toIsPreconnected
  have hex :=
    (GroupoidOver.existsUnique_hom_iff_mapVertexGroup_range_le
      (X := X.obj) (Y := Y.obj) (inst := hX) (ConnectedCovering.isCovering Y) ξ η).2 hEq.le
  let h := hex.choose
  have hIso : IsIso h :=
    (@GroupoidOver.isIso_iff_mapVertexGroup_range_eq _ _ _ X.obj Y.obj hX hY
      (ConnectedCovering.isCovering X) (ConnectedCovering.isCovering Y)
      ξ η h hex.choose_spec.1).2 hEq
  exact ObjectProperty.isoMk _ (@asIso _ _ _ _ h hIso)

/-- Every connected covering of the fundamental groupoid of a connected, locally path-connected
base is isomorphic to the fundamental groupoid of a universal-cover quotient. -/
private theorem universal_cover_orbit_comp_essSurj
    [ConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type u} [TopologicalSpace E] [LocallyPathConnectedSpace E] {p : C(E, B)}
    (hp : IsUniversalCoveringMap p) (e : E) :
    (((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e) ⋙
        fundamentalGroupoidFunctor :
          O(FundamentalGroup B (p e)) ⥤ ConnectedCovering (FundamentalGroupoid B))).EssSurj := by
  let b : FundamentalGroupoid B := FundamentalGroupoid.mk (p e)
  have hConnected : IsConnected (FundamentalGroupoid B) :=
    @FundamentalGroupoid.instIsConnected B _ PathConnectedSpace.of_locallyPathConnectedSpace
  let G := @orbitCategoryToConnectedCovering (FundamentalGroupoid B) _ b hConnected
  have hOrbit : G.IsEquivalence :=
    @orbitCategoryToConnectedCovering_isEquivalence (FundamentalGroupoid B) _ b hConnected
  refine { mem_essImage := ?_ }
  intro Y
  rcases hOrbit.essSurj.mem_essImage Y with
    ⟨H, ⟨iY⟩⟩
  let H' : O(FundamentalGroup B (p e)) := show O(FundamentalGroup B (p e)) from H
  have hcompare :
      ((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e) ⋙
          fundamentalGroupoidFunctor).obj H' ≅
        G.obj H := by
    -- Compare the two orbit models for the subgroup of `End b`.
    exact @universal_cover_orbit_groupoid_covering_iso_orbit_model B _ E _ _ p hConnected hp e H
  -- Compose the objectwise comparison with essential surjectivity of the orbit-model equivalence.
  exact ⟨H', ⟨hcompare ≪≫ iY⟩⟩

/-- Taking fundamental groupoids of universal-cover quotients gives an equivalence from the orbit
category to the connected coverings of the fundamental groupoid of the base. -/
private theorem universal_cover_orbit_comp_isEquivalence
    [ConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type u} [TopologicalSpace E] [LocallyPathConnectedSpace E] {p : C(E, B)}
    (hp : IsUniversalCoveringMap p) (e : E) :
    Functor.IsEquivalence
      (((IsUniversalCoveringMap.universalCoverOrbitFunctor hp e) ⋙
          fundamentalGroupoidFunctor :
            O(FundamentalGroup B (p e)) ⥤ ConnectedCovering (FundamentalGroupoid B))) := by
  let F := IsUniversalCoveringMap.universalCoverOrbitFunctor hp e
  let G := fundamentalGroupoidFunctor (B := B)
  have hF := IsUniversalCoveringMap.universalCoverOrbitFunctor_isEquivalence hp e
  exact
    { faithful := @Functor.Faithful.comp _ _ _ _ _ _ F G hF.faithful
        (fundamentalGroupoidFunctor_faithful (B := B))
      full := @Functor.Full.comp _ _ _ _ _ _ F G hF.full
        (fundamentalGroupoidFunctor_full (B := B))
      essSurj := universal_cover_orbit_comp_essSurj (B := B) hp e }

/-- Over a connected, locally path-connected base with a pointed universal cover having locally
path-connected total space, the fundamental groupoid functor on connected coverings is an equivalence. -/
private theorem fundamentalGroupoidFunctor_isEquivalence_of_universalCover
    [ConnectedSpace B] [LocallyPathConnectedSpace B]
    {E : Type u} [TopologicalSpace E] [LocallyPathConnectedSpace E] {p : C(E, B)}
    (hp : IsUniversalCoveringMap p) (e : E) :
    Functor.IsEquivalence
      (fundamentalGroupoidFunctor :
        ConnectedCoveringSpace B ⥤ ConnectedCovering (FundamentalGroupoid B)) := by
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (IsUniversalCoveringMap.universalCoverOrbitFunctor hp e)
    fundamentalGroupoidFunctor
    (IsUniversalCoveringMap.universalCoverOrbitFunctor_isEquivalence hp e)
    (universal_cover_orbit_comp_isEquivalence hp e)

/-- Over a connected, locally path-connected and semilocally simply connected space `B`,
taking fundamental groupoids gives an equivalence from connected covering spaces of `B`
to connected covering functors over the fundamental groupoid of `B`. -/
instance fundamentalGroupoidFunctor_isEquivalence [ConnectedSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] :
    (fundamentalGroupoidFunctor (B := B)).IsEquivalence := by
  obtain ⟨X, hX⟩ := exists_universalCoveringMap (B := B)
  let p : C(X.left, B) := TopCat.Hom.hom X.hom
  have hp : IsUniversalCoveringMap p := hX
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨e, _⟩ := hp.surjective b
  exact @fundamentalGroupoidFunctor_isEquivalence_of_universalCover B _ _ _ X.left _
    (IsPathConnectedCoveringMap.locallyPathConnectedSpace_totalSpace hp.isPathConnectedCoveringMap)
    p hp e

end ConnectedCoveringSpace
