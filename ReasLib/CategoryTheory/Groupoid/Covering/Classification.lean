/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.GroupoidAction.Associated
public import ReasLib.CategoryTheory.Groupoid.Covering.Connected
public import ReasLib.CategoryTheory.Groupoid.Covering.Orbit
public import ReasLib.CategoryTheory.Action.OrbitCategory
public import ReasLib.CategoryTheory.Action.OrbitCategory.Hom
public import ReasLib.Algebra.Group.Action.QuotientStabilizer

import all ReasLib.CategoryTheory.Action.OrbitCategory.Hom  -- Unfold evaluation at the identity coset.

/-!
# Classification of connected groupoid coverings

For a connected groupoid `B` with base object `b`, a coset action of the vertex group
`End b` induces a transitive action of `B`. Its category of elements gives a connected
covering of `B`. At the point over `b` represented by the identity coset and the
identity arrow, the image of the vertex group recovers the original subgroup.

These constructions identify the orbit category of `End b`, the category of transitive
`B`-actions, and the category of connected coverings of `B` up to equivalence.
-/

public section

universe u v w

namespace CategoryTheory

variable {B : Type u} [Groupoid.{v} B]

variable (b : B) [IsConnected B]

/-- The associated action of an orbit-category object is transitive over a connected base
groupoid. -/
-- Proof sketch: combine the general transitivity theorem for associated actions with the
-- transitivity of the orbit `π(B,b) / H`.
theorem orbitCategoryAssociatedAction_isTransitive
    (H : O(End b)) :
    Functor.IsTransitive (associatedAction b (End b ⧸ H)) := by
  -- The orbit object `π(B,b) / H` is already a transitive `π(B,b)`-set.
  exact associatedAction_isTransitive b
    (S := End b ⧸ H)
    (orbitCategory_obj_isTransitive (End b) H)

/-- The orbit category functor sending `H ≤ π(B,b)` to the transitive `B`-action associated to the
orbit `π(B,b) / H`. -/
@[expose] def orbitCategoryToTransitiveGroupoidAction :
    O(End b) ⥤
      CategoryTheory.ObjectProperty.FullSubcategory
        (Functor.IsTransitive : CategoryTheory.ObjectProperty (B ⥤ Type v)) where
  obj H :=
    ⟨associatedAction b (End b ⧸ H),
      orbitCategoryAssociatedAction_isTransitive b H⟩
  map {H K : O(End b)} φ := ObjectProperty.homMk <|
    (associatedActionHom b φ : associatedAction b (End b ⧸ H) ⟶ associatedAction b (End b ⧸ K))
  map_id H := by
    apply ObjectProperty.hom_ext
    ext x q
    refine Quotient.inductionOn' q ?_
    intro p
    rfl
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext
    ext x q
    refine Quotient.inductionOn' q ?_
    intro p
    rfl

/-- The functor `E(-) : O(π(B,b)) ⥤ Cov(B)` sending an orbit `π(B,b) / H` to its
associated connected covering over `B`. -/
noncomputable abbrev orbitCategoryToConnectedCovering :
    O(End b) ⥤ ConnectedCovering B :=
  orbitCategoryToTransitiveGroupoidAction b ⋙ transitiveGroupoidActionToConnectedCovering

/-- If an orbit morphism `α : H ⟶ K` sends the identity coset of `H` to `γK`, the induced
morphism of connected coverings sends the object represented by `fH` to the object represented
by `(γ ≫ f)K`. On category-of-elements representatives it sends `(f, 1H)` to `(f, γK)`, which
lies in the same diagonal orbit as `(γ ≫ f, 1K)`. -/
theorem orbitCategoryToConnectedCovering_map_objOfHom (b : B)
    {H K : O(End b)} (α : H ⟶ K)
    {γ : End b}
    (hα : (Subgroup.orbitCategoryHomEvalOne H K α : End b ⧸ K) = (γ : End b ⧸ K))
    {x : B} (f : b ⟶ x) :
    (((orbitCategoryToConnectedCovering b).map α).hom.left).obj
      (orbitSubgroupCoveringObjOfHom b (H : Subgroup (End b)) f) =
        orbitSubgroupCoveringObjOfHom b (K : Subgroup (End b)) (γ.asHom ≫ f) := by
  change
    (associatedAction b (End b ⧸ K)).elementsMk x
      (Quotient.mk'' (f, α.toFun ((1 : End b) : End b ⧸ H))) =
    (associatedAction b (End b ⧸ K)).elementsMk x
      (Quotient.mk'' (γ.asHom ≫ f, ((1 : End b) : End b ⧸ K)))
  rw [show α.toFun ((1 : End b) : End b ⧸ H) = (γ : End b ⧸ K) from hα]
  apply congrArg ((associatedAction b (End b ⧸ K)).elementsMk x)
  apply _root_.Quotient.sound
  change
    MulAction.orbitRel (End b) ((b ⟶ x) × (End b ⧸ K))
      (f, (γ : End b ⧸ K)) (γ.asHom ≫ f, ((1 : End b) : End b ⧸ K))
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm]
  refine ⟨γ⁻¹, ?_⟩
  change ((γ⁻¹ : End b) • f, (γ⁻¹ : End b) • (γ : End b ⧸ K)) =
      (γ.asHom ≫ f, ((1 : End b) : End b ⧸ K))
  apply _root_.Prod.ext
  · change (γ⁻¹ : End b) • f = γ.asHom ≫ f
    rw [orbitCoveringHomMulAction_smul, inv_inv]
  · change (((γ⁻¹ : End b) * γ : End b) : End b ⧸ K) = ((1 : End b) : End b ⧸ K)
    simp

/-- The category of elements of the associated action of `π(B,b) / H` projects to `B` as a
covering functor. -/
-- Proof sketch: the projection from the category of elements is surjective on objects because `B`
-- is connected and the orbit action is transitive, while morphisms in the element category are
-- uniquely determined by their image in `B`, giving the required star bijections.
theorem orbitCategoryAssociatedAction_elements_isCovering
    (H : O(End b)) :
    Functor.IsCovering (Functor.Elements.π (associatedAction b (End b ⧸ H))) := by
  simpa using transitiveAction_elements_isCovering
    (associatedAction b (End b ⧸ H))
    (orbitCategoryAssociatedAction_isTransitive b H)

/-- The total groupoid of the associated action of `π(B,b) / H` is connected. -/
-- Proof sketch: transitivity of `associatedAction b (End b ⧸ H)`
-- identifies any two
-- objects in the category of elements by a zigzag over a morphism of `B`; since `B` is a
-- groupoid, these zigzags upgrade to actual isomorphisms, yielding connectedness.
theorem orbitCategoryAssociatedAction_elements_isConnected
    (H : O(End b)) :
    IsConnected (Functor.Elements (associatedAction b (End b ⧸ H))) := by
  simpa using transitiveAction_elements_isConnected
    (associatedAction b (End b ⧸ H))
    (orbitCategoryAssociatedAction_isTransitive b H)

/-- A natural transformation between associated actions is already
determined by its component on the base fiber. -/
private noncomputable def associated_action_to_orbit_morphism
    {H K : O(End b)}
    (η : associatedAction b (End b ⧸ H) ⟶ associatedAction b (End b ⧸ K)) :
    H ⟶ K where
  toFun x :=
    associatedActionBaseEquiv b (End b ⧸ K)
      (η.app b ((associatedActionBaseEquiv b (End b ⧸ H)).symm x))
  map_smul' g x := by
    -- Transport equivariance of `η.app b` through the base-fiber identifications.
    let q := (associatedActionBaseEquiv b (End b ⧸ H)).symm x
    have hq :
        (associatedAction b (End b ⧸ H)).map g.asHom q =
          (associatedActionBaseEquiv b (End b ⧸ H)).symm (g • x) := by
      apply (associatedActionBaseEquiv b (End b ⧸ H)).injective
      dsimp only [q]
      simp only [associatedActionBaseEquiv_map, Equiv.apply_symm_apply]
    have hnat := congrArg (fun k ↦ k.hom q) (η.naturality g.asHom)
    calc
      associatedActionBaseEquiv b (End b ⧸ K)
          (η.app b ((associatedActionBaseEquiv b (End b ⧸ H)).symm (g • x))) =
        associatedActionBaseEquiv b (End b ⧸ K) (η.app b ((associatedAction b (End b ⧸ H)).map g.asHom q)) := by
          rw [← hq]
      _ =
        associatedActionBaseEquiv b (End b ⧸ K)
          ((associatedAction b (End b ⧸ K)).map g.asHom (η.app b q)) := by
          exact congrArg (associatedActionBaseEquiv b (End b ⧸ K)) hnat
      _ = g • associatedActionBaseEquiv b (End b ⧸ K) (η.app b q) := by
          exact associatedActionBaseEquiv_map b (End b ⧸ K) g (η.app b q)

omit [IsConnected B] in
/-- Passing from orbit morphisms to natural transformations of
associated actions is injective. -/
private theorem associatedAction_hom_injective
    (H K : O(End b)) :
    Function.Injective
      (fun φ : H ⟶ K ↦
        (associatedActionHom b φ :
          associatedAction b (End b ⧸ H) ⟶ associatedAction b (End b ⧸ K))) := by
  intro φ ψ hφψ
  apply MulActionHom.ext
  intro x
  have hbase := congrFun (congrArg (fun η ↦ η.app b) hφψ) (Quotient.mk'' (𝟙 b, x))
  apply (associatedActionBaseEquiv b (End b ⧸ K)).symm.injective
  simp only [associatedActionBaseEquiv_symm_apply, associatedActionHom_app_mk] at hbase ⊢
  exact hbase

omit [IsConnected B] in
/-- Every natural transformation between associated orbit actions comes
from a unique morphism in the orbit category. -/
private theorem associatedAction_hom_surjective_to_nattrans
    {H K : O(End b)}
    (η : associatedAction b (End b ⧸ H) ⟶ associatedAction b (End b ⧸ K)) :
    associatedActionHom b (associated_action_to_orbit_morphism (b := b) η) = η := by
  ext x q
  refine Quotient.inductionOn' q ?_
  intro p
  let φ : H ⟶ K := associated_action_to_orbit_morphism (b := b) η
  have hbase :
      η.app b (Quotient.mk'' (𝟙 b, p.2)) = Quotient.mk'' (𝟙 b, φ.toFun p.2) := by
    apply (associatedActionBaseEquiv b (End b ⧸ K)).injective
    calc
      associatedActionBaseEquiv b (End b ⧸ K) (η.app b (Quotient.mk'' (𝟙 b, p.2))) =
          associatedActionBaseEquiv b (End b ⧸ K)
            (η.app b ((associatedActionBaseEquiv b (End b ⧸ H)).symm p.2)) := by
              rw [associatedActionBaseEquiv_symm_apply]
      _ = φ.toFun p.2 := by
            rfl
      _ = associatedActionBaseEquiv b (End b ⧸ K) (Quotient.mk'' (𝟙 b, φ.toFun p.2)) := by
            rw [associatedActionBaseEquiv_mk]
            exact (one_smul (End b) (φ.toFun p.2)).symm
  -- Every class `[f, s]` is obtained from the base class `[𝟙, s]`, so naturality reduces the
  -- comparison to the canonical base representative.
  calc
    (associatedActionHom b (associated_action_to_orbit_morphism (b := b) η)).app x
        (Quotient.mk'' p) =
      (associatedAction b (End b ⧸ K)).map p.1 (Quotient.mk'' (𝟙 b, φ.toFun p.2)) := by
        change Quotient.mk'' (p.1, φ.toFun p.2) = _
        symm
        change Quotient.mk'' ((𝟙 b) ≫ p.1, φ.toFun p.2) = Quotient.mk'' (p.1, φ.toFun p.2)
        simp
    _ = (associatedAction b (End b ⧸ K)).map p.1 (η.app b (Quotient.mk'' (𝟙 b, p.2))) := by
        rw [hbase.symm]
    _ =
      η.app x
        ((associatedAction b (End b ⧸ H)).map p.1 (Quotient.mk'' (𝟙 b, p.2))) := by
        symm
        exact congrArg (fun k ↦ k.hom (Quotient.mk'' (𝟙 b, p.2))) (η.naturality p.1)
    _ = η.app x (Quotient.mk'' p) := by
        have hrepr :
            (associatedAction b (End b ⧸ H)).map p.1 (Quotient.mk'' (𝟙 b, p.2)) =
              Quotient.mk'' p := by
          change Quotient.mk'' ((𝟙 b) ≫ p.1, p.2) = Quotient.mk'' p
          simp
        rw [hrepr]

/-- An equivariant equivalence of `π(B,b)`-sets induces an isomorphism
between the corresponding associated `B`-actions. -/
private noncomputable def associatedAction_iso_of_equivariant_equiv
    {S T : Type v} [MulAction (End b) S] [MulAction (End b) T]
    (e : S ≃ T) (he : ∀ (g : End b) x, e (g • x) = g • e x) :
    associatedAction b S ≅ associatedAction b T where
  hom := associatedActionHom b
    { toFun := e
      map_smul' := he }
  inv := associatedActionHom b
    { toFun := e.symm
      map_smul' := by
        intro g x
        -- The inverse map is equivariant because the forward map intertwines the two actions.
        apply e.injective
        simpa using (he g (e.symm x)).symm }
  hom_inv_id := by
    ext x q
    refine Quotient.inductionOn' q ?_
    intro p
    change Quotient.mk'' (p.1, e.symm (e p.2)) = Quotient.mk'' (p.1, p.2)
    rw [Equiv.symm_apply_apply]
  inv_hom_id := by
    ext x q
    refine Quotient.inductionOn' q ?_
    intro p
    change Quotient.mk'' (p.1, e (e.symm p.2)) = Quotient.mk'' (p.1, p.2)
    rw [Equiv.apply_symm_apply]

/-- Every transitive `B`-action is represented by the orbit of the
stabilizer of a chosen point in the base fiber. -/
private theorem transitive_groupoid_action_iso_quotient_stabilizer
    (T : CategoryTheory.ObjectProperty.FullSubcategory
      (Functor.IsTransitive : CategoryTheory.ObjectProperty (B ⥤ Type v))) :
    ∃ H : O(End b), Nonempty ((orbitCategoryToTransitiveGroupoidAction b).obj H ≅ T) := by
  let A := Functor.vertexGroupMulAction T.obj b
  have hTb := (@MulAction.isTransitive_iff_nonempty_pretransitive _ _ _ A).mp
    ((Functor.isTransitive_iff_forall_vertexGroupMulAction_isTransitive T.obj).mp T.property b)
  rcases hTb.1 with ⟨s₀⟩
  let H : O(End b) := OrbitCategory.ofSubgroup (@MulAction.stabilizer _ _ _ A s₀)
  let e : End b ⧸ H ≃ T.obj.obj b :=
    @quotientStabilizerEquivOfIsPretransitive _ _ _ A hTb.2 s₀
  have he (g : End b) (x : End b ⧸ H) : e (g • x) = A.smul g (e x) :=
    @quotientStabilizerEquivOfIsPretransitive_equivariant _ _ _ A hTb.2 s₀ g x
  let eT := associatedActionVertexGroupIso b T.1
  refine ⟨H, ⟨?_⟩⟩
  -- Lift the underlying `B`-action isomorphism into the full subcategory of transitive actions.
  refine ObjectProperty.isoMk _ ?_
  simpa [orbitCategoryToTransitiveGroupoidAction, H] using
    (@associatedAction_iso_of_equivariant_equiv B _ b _ _ _ A e he).trans eT

/-- Over a connected groupoid, the associated action of each transitive coset action
gives an equivalence from the orbit category to the transitive groupoid actions. -/
instance orbitCategoryToTransitiveGroupoidAction_isEquivalence :
    Functor.IsEquivalence (orbitCategoryToTransitiveGroupoidAction b) where
  faithful := {
    map_injective := by
      intro H K φ ψ h
      exact associatedAction_hom_injective b H K (congrArg (fun k => k.hom) h) }
  full := {
    map_surjective := by
      intro H K η
      refine ⟨associated_action_to_orbit_morphism (b := b) η.hom, ?_⟩
      apply ObjectProperty.hom_ext
      exact associatedAction_hom_surjective_to_nattrans (b := b) η.hom }
  essSurj := {
    mem_essImage := transitive_groupoid_action_iso_quotient_stabilizer b }

/-- The point over `b` in the connected cover associated to `H` represented by the
identity arrow and the identity coset. -/
@[expose] def orbitCategoryToConnectedCovering_basepoint (H : O(End b)) :
    ((orbitCategoryToConnectedCovering b).obj H).obj.projection.Fiber b :=
  ⟨orbitSubgroupCoveringObjOfHom b (H : Subgroup (End b)) (𝟙 b), rfl⟩

omit [IsConnected B] in
/-- The transported vertex subgroup of a fiber point is its stabilizer for
direct translation by endomorphisms of the base. -/
private theorem fiber_point_stabilizer_eq_mapVertexGroup_range_end
    {E : Type w} [Groupoid.{v} E] {p : E ⥤ B}
    (hp : Functor.IsCovering p) (x : p.Fiber b) :
    @MulAction.stabilizer _ _ _ (Functor.vertexGroupMulAction (hp.fiberTranslationFunctor) b) x =
      loopSubgroupToEndSubgroup b (x.2 ▸ (p.mapVertexGroup x.1).range) := by
  rcases x with ⟨e, rfl⟩
  refine (hp.vertexGroupMulAction_basepoint_stabilizer_eq_mapVertexGroup_range e).trans ?_
  ext γ
  change (∃ δ : End e, Functor.mapEnd e p δ = γ) ↔ ∃ δ : e ⟶ e, p.map δ = γ.asHom
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨δ.asHom, congrArg End.asHom hδ⟩
  · rintro ⟨δ, hδ⟩
    exact ⟨End.of δ, End.ext hδ⟩

omit [IsConnected B] in
/-- The identity-arrow class of the identity coset has the same stabilizer
as that coset in the original action. -/
private theorem associatedAction_identity_class_stabilizer_eq_identity_coset_stabilizer
    (H : O(End b)) :
    @MulAction.stabilizer _ _ _
      (Functor.vertexGroupMulAction (associatedAction b (End b ⧸ H)) b)
      (Quotient.mk'' (𝟙 b, ((1 : End b) : End b ⧸ H))) =
      MulAction.stabilizer (End b) ((1 : End b) : End b ⧸ H) := by
  ext g
  let c : End b ⧸ H := (1 : End b)
  let q : associatedActionObj b (End b ⧸ H) b := Quotient.mk'' (𝟙 b, c)
  let e := associatedActionBaseEquiv b (End b ⧸ H)
  change (associatedAction b (End b ⧸ H)).map g.asHom q = q ↔ g • c = c
  have hq : e q = c :=
    (associatedActionBaseEquiv_mk b (End b ⧸ H) 1 c).trans (one_smul (End b) c)
  have hmap : e ((associatedAction b (End b ⧸ H)).map g.asHom q) = g • c :=
    (associatedActionBaseEquiv_map b (End b ⧸ H) g q).trans (congrArg (fun s => g • s) hq)
  exact ⟨fun h => hmap.symm.trans ((congrArg e h).trans hq),
    fun h => e.injective (hmap.trans (h.trans hq.symm))⟩

omit [IsConnected B] in
/-- Identifying the fiber of the elements projection with the functor value
identifies stabilizers for the direct endomorphism actions. -/
private theorem elementsProjectionFiberEquiv_stabilizer_end
    (T : B ⥤ Type v) (hp : Functor.IsCovering (Functor.Elements.π T)) (t : T.obj b) :
    @MulAction.stabilizer _ _ _
      (Functor.vertexGroupMulAction hp.fiberTranslationFunctor b)
      ((elementsProjectionFiberEquiv T b).symm t) =
    @MulAction.stabilizer _ _ _ (Functor.vertexGroupMulAction T b) t := by
  ext g
  change Functor.IsCovering.fiberTranslationMap hp g.asHom _ = _ ↔ T.map g.asHom t = t
  rw [← (elementsProjectionFiberEquiv T b).injective.eq_iff,
    elementsProjectionFiberEquiv_map, Equiv.apply_symm_apply]

/-- The identity-class fiber point of an orbit covering has stabilizer `H`. -/
private theorem orbitCategoryAssociatedAction_basepoint_stabilizer_eq_subgroup
    (H : O(End b)) :
    @MulAction.stabilizer _ _ _
      (Functor.vertexGroupMulAction
        (orbitCategoryAssociatedAction_elements_isCovering b H).fiberTranslationFunctor b)
      (orbitCategoryToConnectedCovering_basepoint b H) = H.toSubgroup := by
  refine (elementsProjectionFiberEquiv_stabilizer_end b _ _ _).trans ?_
  exact (associatedAction_identity_class_stabilizer_eq_identity_coset_stabilizer b H).trans
    (MulAction.stabilizer_quotient H.toSubgroup)

/-- At the identity-class point of the cover associated to `H`, the image of the vertex
group, transported to `b` and viewed in `End b`, is `H`. -/
theorem orbitCategoryToConnectedCovering_basepoint_range (H : O(End b)) :
    let p := ((orbitCategoryToConnectedCovering b).obj H).obj.projection
    let y := orbitCategoryToConnectedCovering_basepoint b H
    loopSubgroupToEndSubgroup b (y.2 ▸ (p.mapVertexGroup y.1).range) = H.toSubgroup := by
  exact ((fiber_point_stabilizer_eq_mapVertexGroup_range_end b
    (ConnectedCovering.isCovering ((orbitCategoryToConnectedCovering b).obj H))
    (orbitCategoryToConnectedCovering_basepoint b H)).symm).trans
    (orbitCategoryAssociatedAction_basepoint_stabilizer_eq_subgroup b H)

/-- Every connected covering is isomorphic to the orbit cover attached
to the subgroup carried by a chosen point in the fiber over `b`. -/
private theorem orbit_covering_iso_of_connected_covering
    (X : ConnectedCovering B) (x0 : X.obj.projection.Fiber b) :
    ∃ H : O(End b), Nonempty (((orbitCategoryToConnectedCovering b).obj H) ≅ X) := by
  let hpX : Functor.IsCovering X.obj.projection := ConnectedCovering.isCovering X
  let hactX : MulAction (End b) (X.obj.projection.Fiber b) :=
    Functor.vertexGroupMulAction (Functor.IsCovering.fiberTranslationFunctor hpX) b
  let H : O(End b) := OrbitCategory.ofSubgroup (@MulAction.stabilizer _ _ _ hactX x0)
  let Ycov : ConnectedCovering B := (orbitCategoryToConnectedCovering b).obj H
  let Y : GroupoidOver B := Ycov.obj
  let y0 : Y.projection.Fiber b := orbitCategoryToConnectedCovering_basepoint b H
  let hpY : Functor.IsCovering Y.projection := ConnectedCovering.isCovering Ycov
  have hsource_end :
      loopSubgroupToEndSubgroup b (y0.2 ▸ (Y.projection.mapVertexGroup y0.1).range) =
        H.toSubgroup :=
    orbitCategoryToConnectedCovering_basepoint_range b H
  -- Compute the chosen subgroup carried by the target basepoint in the same owner.
  have htarget_end :
      loopSubgroupToEndSubgroup b (x0.2 ▸ (X.obj.projection.mapVertexGroup x0.1).range) =
        H.toSubgroup := by
    change loopSubgroupToEndSubgroup b (x0.2 ▸ (X.obj.projection.mapVertexGroup x0.1).range) =
      @MulAction.stabilizer _ _ _ hactX x0
    symm
    simpa [H, hpX] using
      fiber_point_stabilizer_eq_mapVertexGroup_range_end
        (b := b) (p := X.obj.projection) hpX x0
  have hEq_end :
      loopSubgroupToEndSubgroup b (y0.2 ▸ (Y.projection.mapVertexGroup y0.1).range) =
        loopSubgroupToEndSubgroup b (x0.2 ▸ (X.obj.projection.mapVertexGroup x0.1).range) := by
    calc
      loopSubgroupToEndSubgroup b (y0.2 ▸ (Y.projection.mapVertexGroup y0.1).range) =
          H.toSubgroup := hsource_end
      _ =
          loopSubgroupToEndSubgroup b (x0.2 ▸ (X.obj.projection.mapVertexGroup x0.1).range) := by
            exact htarget_end.symm
  -- Convert the `End`-owner equality back to the loop-owner equality used by the classifiers.
  have hEq :
      y0.2 ▸ (Y.projection.mapVertexGroup y0.1).range =
        x0.2 ▸ (X.obj.projection.mapVertexGroup x0.1).range :=
    (loopSubgroupToEndSubgroup_injective (b := b)) hEq_end
  have hY : IsConnected Y.left := ConnectedCovering.isConnected Ycov
  obtain ⟨h, hh, _⟩ :=
    (GroupoidOver.existsUnique_hom_iff_mapVertexGroup_range_le
      (b := b) (X := Y) (Y := X.obj) (inst := hY) (hy := hpX) (e := y0) (e' := x0)).2 hEq.le
  have hX : IsPreconnected X.obj.left := (ConnectedCovering.isConnected X).toIsPreconnected
  have hIso : IsIso h :=
    (@GroupoidOver.isIso_iff_mapVertexGroup_range_eq _ _ b Y X.obj hY hX
      hpY hpX y0 x0 h hh).2 hEq
  refine ⟨H, ⟨?_⟩⟩
  -- Package the underlying owner-level isomorphism into the full subcategory of coverings.
  exact ObjectProperty.isoMk _ (@asIso _ _ _ _ h hIso)

/-- For a connected groupoid with base object `b`, the orbit category of `End b` is
equivalent to the category of connected coverings through the associated covering functor. -/
instance orbitCategoryToConnectedCovering_isEquivalence :
    Functor.IsEquivalence (orbitCategoryToConnectedCovering b) where
  faithful := Functor.Faithful.comp (F := orbitCategoryToTransitiveGroupoidAction b)
    (G := transitiveGroupoidActionToConnectedCovering)
  full := Functor.Full.comp (F := orbitCategoryToTransitiveGroupoidAction b)
    (G := transitiveGroupoidActionToConnectedCovering)
  essSurj := {
    mem_essImage := by
      intro X
      obtain ⟨x, hx⟩ := (ConnectedCovering.isCovering X).obj_surjective b
      exact orbit_covering_iso_of_connected_covering b X ⟨x, hx⟩ }

/-- The category of elements gives an equivalence between transitive actions of a
connected groupoid and its connected coverings. -/
instance transitiveGroupoidActionToConnectedCovering_isEquivalence :
    Functor.IsEquivalence (transitiveGroupoidActionToConnectedCovering (B := B)) := by
  classical
  let b : B := Classical.choice inferInstance
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (orbitCategoryToTransitiveGroupoidAction b) transitiveGroupoidActionToConnectedCovering
    (orbitCategoryToTransitiveGroupoidAction_isEquivalence b)
    (orbitCategoryToConnectedCovering_isEquivalence b)

end CategoryTheory

end
