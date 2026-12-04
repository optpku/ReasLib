/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

import ReasLib.AlgebraicTopology.FundamentalGroupoid
public import ReasLib.CategoryTheory.Groupoid.Covering
public import ReasLib.CategoryTheory.Groupoid.FiberTranslation
public import ReasLib.Topology.Covering.PathConnected
public import ReasLib.Topology.Homotopy.Lifting
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Covering maps and fundamental groupoids

A path-connected covering map induces a covering functor between fundamental
groupoids. The functor's fiber over a base point identifies with the ordinary
fiber of the covering map. Translation along a path class sends a point of the
source fiber to the endpoint of the lifted path, and the fibers over a
path-connected base all have the same cardinality.

With a path-connected, locally path-connected total space, the fundamental
group of the base acts transitively on a fiber by monodromy. The stabilizer of
a point in the fiber is the image of the fundamental group of the total space
based at that point.

## References

* J. Peter May, *A Concise Course in Algebraic Topology* (1999), Sections 3.3 and 3.7.
-/

public section

universe u v

open CategoryTheory FundamentalGroupoid
open scoped Cardinal FundamentalGroup unitInterval

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

namespace IsPathConnectedCoveringMap

variable {p : E → B}

/-- The functor on fundamental groupoids induced by a path-connected covering map. -/
noncomputable abbrev fundamentalGroupoidMap (hp : IsPathConnectedCoveringMap p) :
    FundamentalGroupoid E ⥤ FundamentalGroupoid B :=
  FundamentalGroupoid.map ⟨p, hp.isCoveringMap.continuous⟩

private theorem fundamentalGroupoidMap_obj_eq (hp : IsPathConnectedCoveringMap p) {b : B}
    (e : p ⁻¹' {b}) : hp.fundamentalGroupoidMap.obj (mk e.1) = mk b := by
  rcases e with ⟨e, he⟩
  change p e = b at he
  subst he
  rfl

/-- The fiber of the induced functor on fundamental groupoids over `mk b` identifies with the
ordinary fiber of the covering map over `b`. -/
@[expose] noncomputable def fundamentalGroupoidMapFiberEquiv (hp : IsPathConnectedCoveringMap p) (b : B) :
    hp.fundamentalGroupoidMap.Fiber (mk b) ≃ p ⁻¹' {b} where
  toFun x := ⟨x.1.as, by
    change p x.1.as = b
    simpa [IsPathConnectedCoveringMap.fundamentalGroupoidMap] using
      congrArg FundamentalGroupoid.as x.2⟩
  invFun e := ⟨mk e.1, by exact fundamentalGroupoidMap_obj_eq hp e⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    apply Subtype.ext
    ext
    rfl
  right_inv e := by
    apply Subtype.ext
    rfl

/-- For fixed endpoints, the induced map on fundamental groupoid morphisms is injective. -/
private theorem fundamentalGroupoidMap_hom_injective (hp : IsPathConnectedCoveringMap p) (e y : E) :
    Function.Injective fun f : mk e ⟶ mk y => hp.fundamentalGroupoidMap.map f := by
  exact hp.isCoveringMap.injective_path_homotopic_map e y

/-- The endpoint of the lifted representative path lies over the
target endpoint of the base path. -/
private theorem liftPath_endpoint_eq_target (hp : IsPathConnectedCoveringMap p) {b : B}
    (e : E) (γ : Path (p e) b) :
    p (hp.isCoveringMap.liftPath γ e γ.source 1) = b := by
  -- Evaluate the projection of the lifted path at the endpoint.
  simpa using (congr_fun (hp.isCoveringMap.liftPath_lifts γ e γ.source) 1).trans γ.target

/-- Projecting the chosen lifted path back to the base recovers the
original representative path after the canonical endpoint cast. -/
private theorem liftPath_projection_eq_path (hp : IsPathConnectedCoveringMap p) {b : B}
    (e : E) (γ : Path (p e) b) :
    ((Path.mk (hp.isCoveringMap.liftPath γ e γ.source)
      (hp.isCoveringMap.liftPath_zero γ e γ.source) rfl).map hp.isCoveringMap.continuous).cast rfl
      (liftPath_endpoint_eq_target hp e γ).symm = γ := by
  -- The lifted path was defined so that its projection agrees pointwise with `γ`.
  ext t
  simpa using congr_fun (hp.isCoveringMap.liftPath_lifts γ e γ.source) t

/-- The class of a projected lifted path recovers the original base path class after
transport along the lifted endpoint equality. -/
private theorem lifted_path_projects_to_base_class (hp : IsPathConnectedCoveringMap p)
    {e : E} {b : B} (γ : Path (p e) b) :
    ((Path.Homotopic.Quotient.mk
        (Path.mk (hp.isCoveringMap.liftPath γ e γ.source)
          (hp.isCoveringMap.liftPath_zero γ e γ.source) rfl)).map
      ⟨p, hp.isCoveringMap.continuous⟩).cast rfl
      (liftPath_endpoint_eq_target hp e γ).symm =
        Path.Homotopic.Quotient.mk γ := by
  -- Move the map through the quotient and use the pointwise projection identity.
  change Path.Homotopic.Quotient.mk
      (((Path.mk (hp.isCoveringMap.liftPath γ e γ.source)
        (hp.isCoveringMap.liftPath_zero γ e γ.source) rfl).map
          hp.isCoveringMap.continuous).cast rfl
        (liftPath_endpoint_eq_target hp e γ).symm) =
    Path.Homotopic.Quotient.mk γ
  exact congrArg Path.Homotopic.Quotient.mk (liftPath_projection_eq_path hp e γ)

/-- Transport of a path-homotopy class along an endpoint equality
agrees with the explicit `Path.Homotopic.Quotient.cast`. -/
private theorem quotient_cast_eq {x y z : B} (q : Path.Homotopic.Quotient x z) (h : y = z) :
    cast (congrArg (Path.Homotopic.Quotient x) h.symm) q = q.cast rfl h := by
  -- Both sides are the same transport; only the packaging differs.
  apply eq_of_heq
  cases h
  simp

/-- Changing the endpoint of a path class by an equality only
changes the codomain bookkeeping of the corresponding star object. -/
private theorem under_mk_fromPath_cast_eq {x y z : B} (q : Path.Homotopic.Quotient x z)
    (h : y = z) :
    (Under.mk (fromPath q) : Under (mk x)) = Under.mk (fromPath (q.cast rfl h)) := by
  -- After identifying the endpoints, the cast is trivial.
  cases h
  simp

/-- Every arrow in the star of `mk (p e)` has a preimage obtained by
lifting a representative path from `e`. -/
private theorem fundamentalGroupoidMap_star_surjective (hp : IsPathConnectedCoveringMap p) (e : E) :
    Function.Surjective
      ((Under.post hp.fundamentalGroupoidMap : Under (mk e) ⥤ Under (mk (p e))).obj) := by
  intro y
  -- Reduce the target star object to a single representative path in the base.
  obtain ⟨⟨b⟩, f, rfl⟩ := Under.mk_surjective y
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
  let δ : Path e (hp.isCoveringMap.liftPath γ e γ.source 1) :=
    Path.mk (hp.isCoveringMap.liftPath γ e γ.source)
      (hp.isCoveringMap.liftPath_zero γ e γ.source) rfl
  refine ⟨Under.mk (fromPath ⟦δ⟧), ?_⟩
  have hleft :
      Under.mk (fromPath ((Path.Homotopic.Quotient.mk δ).map
        ⟨p, hp.isCoveringMap.continuous⟩)) =
        Under.mk (fromPath (((Path.Homotopic.Quotient.mk δ).map
          ⟨p, hp.isCoveringMap.continuous⟩).cast rfl
            (liftPath_endpoint_eq_target hp e γ).symm)) :=
    -- Replace the literal codomain by the endpoint identified from the lifted path.
    under_mk_fromPath_cast_eq _ (liftPath_endpoint_eq_target hp e γ).symm
  -- The chosen lifted representative maps back to the original base-star object.
  exact hleft.trans (congrArg Under.mk (congrArg fromPath (lifted_path_projects_to_base_class hp γ)))

/-- Uniqueness of lifted representatives makes the induced star map
injective. -/
private theorem fundamentalGroupoidMap_star_injective (hp : IsPathConnectedCoveringMap p) (e : E) :
    Function.Injective
      ((Under.post hp.fundamentalGroupoidMap : Under (mk e) ⥤ Under (mk (p e))).obj) := by
  intro u v h
  -- Write both star objects as actual path classes starting at `e`.
  obtain ⟨⟨e₁⟩, fu, rfl⟩ := Under.mk_surjective u
  obtain ⟨⟨e₂⟩, fv, rfl⟩ := Under.mk_surjective v
  obtain ⟨γu, rfl⟩ := Path.Homotopic.Quotient.mk_surjective fu
  obtain ⟨γv, rfl⟩ := Path.Homotopic.Quotient.mk_surjective fv
  have hs :
      Under.mk (fromPath ((Path.Homotopic.Quotient.mk γu).map
        ⟨p, hp.isCoveringMap.continuous⟩)) =
        Under.mk (fromPath ((Path.Homotopic.Quotient.mk γv).map
          ⟨p, hp.isCoveringMap.continuous⟩)) := by
    exact h
  injections hs
  rename_i hmap hb
  let hβα : Path.Homotopic.Quotient (p e) (p e₂) = Path.Homotopic.Quotient (p e) (p e₁) :=
    congrArg (Path.Homotopic.Quotient (p e)) hb.symm
  have htype :
      type_eq_of_heq hmap.symm = congrArg (fun y ↦ mk (p e) ⟶ mk y) hb.symm := by
    apply Subsingleton.elim
  have hEq :
      fromPath ((Path.Homotopic.Quotient.mk γu).map
        ⟨p, hp.isCoveringMap.continuous⟩) =
        cast (congrArg (fun y ↦ mk (p e) ⟶ mk y) hb.symm)
          (fromPath ((Path.Homotopic.Quotient.mk γv).map
            ⟨p, hp.isCoveringMap.continuous⟩)) := by
    -- Convert the heterogeneous equality from `injections` into an ordinary equality with cast.
    rw [← htype]
    exact (eq_cast_iff_heq).2 hmap
  have hproj_eq0 :
      Path.Homotopic.Quotient.mk (γu.map hp.isCoveringMap.continuous) =
        cast hβα (Path.Homotopic.Quotient.mk (γv.map hp.isCoveringMap.continuous)) := by
    exact hEq
  have hproj_eq :
      Path.Homotopic.Quotient.mk (γu.map hp.isCoveringMap.continuous) =
        (Path.Homotopic.Quotient.mk (γv.map hp.isCoveringMap.continuous)).cast rfl hb := by
    -- Replace the generic transport by the explicit quotient cast.
    exact hproj_eq0.trans (quotient_cast_eq _ hb)
  have hproj_hom :
      (γu.map hp.isCoveringMap.continuous).Homotopic
        ((γv.map hp.isCoveringMap.continuous).cast rfl hb) := by
    -- Equal projected path classes are homotopic representatives.
    exact (Path.Homotopic.Quotient.eq).1 hproj_eq
  have hγu :
      γu.toContinuousMap =
        hp.isCoveringMap.liftPath (γu.map hp.isCoveringMap.continuous) e
          (γu.map hp.isCoveringMap.continuous).source := by
    -- `γu` is itself the canonical lift of its projection starting at `e`.
    exact (hp.isCoveringMap.eq_liftPath_iff'
      (γu.map hp.isCoveringMap.continuous).source).2 ⟨rfl, γu.source⟩
  have hγv_cast :
      γv.toContinuousMap =
        hp.isCoveringMap.liftPath ((γv.map hp.isCoveringMap.continuous).cast rfl hb) e
          ((γv.map hp.isCoveringMap.continuous).cast rfl hb).source := by
    -- The same uniqueness statement applies to the recast projection of `γv`.
    refine (hp.isCoveringMap.eq_liftPath_iff'
      ((γv.map hp.isCoveringMap.continuous).cast rfl hb).source).2 ?_
    constructor
    · ext t
      simp [Path.cast]
    · exact γv.source
  have hend : e₁ = e₂ := by
    have hγu1 :
        e₁ =
          hp.isCoveringMap.liftPath (γu.map hp.isCoveringMap.continuous) e
            (γu.map hp.isCoveringMap.continuous).source 1 := by
      simpa using congrArg (fun f : C(↑unitInterval, E) => f 1) hγu
    have hγv1 :
        hp.isCoveringMap.liftPath ((γv.map hp.isCoveringMap.continuous).cast rfl hb) e
            ((γv.map hp.isCoveringMap.continuous).cast rfl hb).source 1 = e₂ := by
      simpa using congrArg (fun f : C(↑unitInterval, E) => f 1) hγv_cast.symm
    -- Homotopic base paths have lifts with the same endpoint.
    calc
      e₁ =
          hp.isCoveringMap.liftPath (γu.map hp.isCoveringMap.continuous) e
            (γu.map hp.isCoveringMap.continuous).source 1 := hγu1
      _ =
          hp.isCoveringMap.liftPath ((γv.map hp.isCoveringMap.continuous).cast rfl hb) e
            ((γv.map hp.isCoveringMap.continuous).cast rfl hb).source 1 := by
          exact hp.isCoveringMap.liftPath_apply_one_eq_of_homotopic hproj_hom e rfl
      _ = e₂ := hγv1
  subst e₁
  have hmap_eq_same :
      fromPath ((Path.Homotopic.Quotient.mk γu).map
        ⟨p, hp.isCoveringMap.continuous⟩) =
        fromPath ((Path.Homotopic.Quotient.mk γv).map
          ⟨p, hp.isCoveringMap.continuous⟩) := by
    -- Once the endpoints coincide, the heterogeneous image equality becomes ordinary equality.
    exact eq_of_heq hmap
  have horig :
      fromPath (Path.Homotopic.Quotient.mk γu) =
        fromPath (Path.Homotopic.Quotient.mk γv) :=
    fundamentalGroupoidMap_hom_injective hp e e₂ hmap_eq_same
  -- Injectivity on the fixed-endpoint Hom-set recovers equality in the original star.
  exact congrArg Under.mk horig

/-- A path-connected covering map `p : E → B` induces a covering functor
`hp.fundamentalGroupoidMap : Π(E) ⥤ Π(B)` of fundamental groupoids. -/
-- Proof sketch: surjectivity on objects comes from `hp.surjective`. For each `e : E`, unique path
-- lifting gives existence and uniqueness of lifts of arrows in the star of `p e`, while
-- homotopy-invariance of lifted endpoints makes the lifted star map well defined on fundamental
-- groupoid morphisms.
theorem fundamentalGroupoidMap_isCovering (hp : IsPathConnectedCoveringMap p) :
    Functor.IsCovering hp.fundamentalGroupoidMap := by
  classical
  refine ⟨?_, ?_⟩
  · -- Surjectivity on objects comes directly from surjectivity of the covering map.
    intro y
    rcases y with ⟨b⟩
    obtain ⟨e, rfl⟩ := hp.surjective b
    exact ⟨mk e, rfl⟩
  · -- For a fixed source point, the star map encodes unique lifting of path classes.
    rintro ⟨e⟩
    exact ⟨fundamentalGroupoidMap_star_injective hp e, fundamentalGroupoidMap_star_surjective hp e⟩

/-- Any two fibers of a path-connected covering map over a path-connected base have the
same cardinality. A base path gives an arrow between the corresponding objects in the
fundamental groupoid, and the induced covering functor's fibers identify with the ordinary
fibers. -/
theorem fiber_cardinal_eq (hp : IsPathConnectedCoveringMap p) [PathConnectedSpace B] (b b' : B) :
    #(p ⁻¹' {b}) = #(p ⁻¹' {b'}) := by
  let f : mk b ⟶ mk b' := fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b b'))
  calc
    #(p ⁻¹' {b}) = #(hp.fundamentalGroupoidMap.Fiber (mk b)) :=
      Cardinal.mk_congr (hp.fundamentalGroupoidMapFiberEquiv b).symm
    _ = #(hp.fundamentalGroupoidMap.Fiber (mk b')) :=
      Functor.IsCovering.fiber_cardinal_eq_of_hom hp.fundamentalGroupoidMap_isCovering f
    _ = #(p ⁻¹' {b'}) := Cardinal.mk_congr (hp.fundamentalGroupoidMapFiberEquiv b')

/-- Fiber translation on ordinary fibers, obtained by transporting the categorical fiber
translation for the induced fundamental groupoid functor across the canonical fiber
equivalences. -/
noncomputable abbrev fiberTranslationMap (hp : IsPathConnectedCoveringMap p) {b₀ b₁ : B}
    (f : mk b₀ ⟶ mk b₁) : p ⁻¹' {b₀} → p ⁻¹' {b₁} :=
  hp.fundamentalGroupoidMapFiberEquiv b₁ ∘
    Functor.IsCovering.fiberTranslationMap hp.fundamentalGroupoidMap_isCovering f ∘
    (hp.fundamentalGroupoidMapFiberEquiv b₀).symm

/-- Evaluating ordinary fiber translation first identifies the source point with a point of the
categorical fiber, then translates it and identifies the result with an ordinary fiber point. -/
@[simp] theorem fiberTranslationMap_apply (hp : IsPathConnectedCoveringMap p) {b₀ b₁ : B}
    (f : mk b₀ ⟶ mk b₁) (e : p ⁻¹' {b₀}) :
    hp.fiberTranslationMap f e =
      hp.fundamentalGroupoidMapFiberEquiv b₁
        (Functor.IsCovering.fiberTranslationMap hp.fundamentalGroupoidMap_isCovering f
          ((hp.fundamentalGroupoidMapFiberEquiv b₀).symm e)) :=
  rfl

/-- The categorical star lift of a path class is the under-object represented by the lifted
path starting at the chosen point. -/
private theorem starLift_fromPath_eq_lifted_under (hp : IsPathConnectedCoveringMap p)
    {e : E} {b : B} (γ : Path (p e) b) :
    Functor.IsCovering.starLift hp.fundamentalGroupoidMap_isCovering
      (fromPath (.mk γ)) ⟨mk e, rfl⟩ =
      Under.mk
        (fromPath
          (Path.Homotopic.Quotient.mk
            (Path.mk (hp.isCoveringMap.liftPath γ e γ.source)
              (hp.isCoveringMap.liftPath_zero γ e γ.source) rfl))) := by
  let δ : Path e (hp.isCoveringMap.liftPath γ e γ.source 1) :=
    Path.mk (hp.isCoveringMap.liftPath γ e γ.source)
      (hp.isCoveringMap.liftPath_zero γ e γ.source) rfl
  have hpost :
      (Under.post hp.fundamentalGroupoidMap).obj
          (Under.mk (fromPath (Path.Homotopic.Quotient.mk δ))) =
        Under.mk (fromPath (.mk γ)) := by
    have hcast := under_mk_fromPath_cast_eq
      ((Path.Homotopic.Quotient.mk δ).map ⟨p, hp.isCoveringMap.continuous⟩)
      (liftPath_endpoint_eq_target hp e γ).symm
    exact hcast.trans (congrArg Under.mk (congrArg fromPath
      (lifted_path_projects_to_base_class hp γ)))
  -- Compare the two lifts after applying the injective star map.
  apply (hp.fundamentalGroupoidMap_isCovering.star_bijective (mk e)).injective
  exact (Functor.IsCovering.starLift_post_eq hp.fundamentalGroupoidMap_isCovering
    (fromPath (.mk γ)) ⟨mk e, rfl⟩).trans hpost.symm

/-- Fiber translation along a represented path class sends a point over its literal image to
the endpoint of the lifted path. -/
private theorem fiberTranslationMap_fromPath_eq_endpoint (hp : IsPathConnectedCoveringMap p)
    {e : E} {b : B} (γ : Path (p e) b) :
    hp.fiberTranslationMap (fromPath (.mk γ)) ⟨e, rfl⟩ =
      ⟨hp.isCoveringMap.liftPath γ e γ.source 1,
        (congr_fun (hp.isCoveringMap.liftPath_lifts γ e γ.source) 1).trans γ.target⟩ := by
  apply Subtype.ext
  exact congrArg (fun x : Under (mk e) => x.right.as)
    (starLift_fromPath_eq_lifted_under hp γ)

/-- For a path-connected covering map, categorical fiber translation transported to ordinary
fibers agrees with monodromy along every fundamental groupoid arrow. Both send each starting
point to the endpoint of the lifted path class. -/
theorem fiberTranslationMap_eq_monodromy (hp : IsPathConnectedCoveringMap p)
    {b₀ b₁ : B} (f : mk b₀ ⟶ mk b₁) :
    hp.fiberTranslationMap f = hp.isCoveringMap.monodromy f := by
  funext x
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
  rcases x with ⟨e, rfl⟩
  -- Compare both maps on a literal basepoint fiber by the explicit lifted-path formula.
  rw [fiberTranslationMap_fromPath_eq_endpoint hp γ]
  rfl

/-- Evaluating fiber translation on the homotopy class of a path gives the endpoint of the lifted
representative path starting at the chosen point of the fiber. -/
theorem fiberTranslationMap_fromPath_eq_liftPath_endpoint
    (hp : IsPathConnectedCoveringMap p) {b₀ b₁ : B} (γ : Path b₀ b₁) (e : p ⁻¹' {b₀}) :
    hp.fiberTranslationMap (fromPath (.mk γ)) e =
      ⟨hp.isCoveringMap.liftPath γ e.1 (γ.source.trans e.2.symm) 1,
        (congr_fun (hp.isCoveringMap.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) 1).trans
          γ.target⟩ := by
  rw [fiberTranslationMap_eq_monodromy]
  rfl

/-- The action of `π₁(B, b)` on the ordinary fiber over `b`, obtained by transporting
categorical fiber translation across the canonical fiber equivalence. A loop acts by
direct translation, which agrees with monodromy. -/
@[expose, reducible] noncomputable def fiberMonodromyMulAction
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsPathConnectedCoveringMap p) (b : B) :
    MulAction (FundamentalGroup B b) (p ⁻¹' {b}) where
  smul γ x := hp.fiberTranslationMap γ.toPath x
  one_smul x := by
    change hp.fiberTranslationMap (1 : FundamentalGroup B b).toPath x = x
    rw [fiberTranslationMap_eq_monodromy]
    change hp.isCoveringMap.monodromy (1 : FundamentalGroup B b) x = x
    rw [FundamentalGroup.one_def]
    exact congrFun (hp.isCoveringMap.monodromy_refl (x := b)) x
  mul_smul γ₁ γ₂ x := by
    change hp.fiberTranslationMap (γ₁ * γ₂).toPath x =
      hp.fiberTranslationMap γ₁.toPath (hp.fiberTranslationMap γ₂.toPath x)
    simp only [fiberTranslationMap_eq_monodromy]
    change hp.isCoveringMap.monodromy (γ₁ * γ₂ : FundamentalGroup B b) x =
      hp.isCoveringMap.monodromy γ₁ (hp.isCoveringMap.monodromy γ₂ x)
    rw [FundamentalGroup.mul_def, IsCoveringMap.monodromy_trans_apply]

/-- The canonical equivalence from the categorical fiber to the ordinary fiber carries
categorical translation along a loop to ordinary fiber translation along that loop. -/
theorem fundamentalGroupoidMapFiberEquiv_fiberTranslation
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsPathConnectedCoveringMap p) (b : B) (γ : FundamentalGroup B b)
    (ξ : hp.fundamentalGroupoidMap.Fiber (mk b)) :
    hp.fundamentalGroupoidMapFiberEquiv b
        (Functor.IsCovering.fiberTranslationMap
          hp.fundamentalGroupoidMap_isCovering γ.toPath ξ) =
      hp.fiberTranslationMap γ.toPath (hp.fundamentalGroupoidMapFiberEquiv b ξ) := by
  rw [fiberTranslationMap_apply, Equiv.symm_apply_apply]

section

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- Membership in the ordinary image subgroup is equivalent to
membership of the corresponding loop morphism in the image of the induced functor on vertex
groups. -/
theorem mem_fundamentalGroup_range_iff_toPath_mem_mapVertexGroup_range
    (hp : IsPathConnectedCoveringMap p) (e : E) (γ : FundamentalGroup B (p e)) :
    γ ∈ (FundamentalGroup.map p e).range ↔
      γ.toPath ∈
        (hp.fundamentalGroupoidMap.mapVertexGroup (FundamentalGroupoid.mk e)).range := by
  constructor
  · rintro ⟨δ, rfl⟩
    exact ⟨δ.toPath, rfl⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨FundamentalGroup.fromPath δ, ?_⟩
    exact hδ

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E]

/-- The monodromy action of `π₁(B, p e)` on the fiber over `p e` is pretransitive
when the covering's total space is path-connected and locally path-connected. -/
theorem fiberMonodromyMulAction_isPretransitive
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    @MulAction.IsPretransitive (FundamentalGroup B (p e)) (p ⁻¹' {p e})
      (fiberMonodromyMulAction hp (p e)).toSMul := by
  let b := FundamentalGroupoid.mk (p e)
  let ξ₀ : hp.fundamentalGroupoidMap.Fiber b := ⟨FundamentalGroupoid.mk e, rfl⟩
  let equiv := hp.fundamentalGroupoidMapFiberEquiv (p e)
  let covering := hp.fundamentalGroupoidMap_isCovering
  refine (@MulAction.isPretransitive_iff_base _ _ _ (fiberMonodromyMulAction hp (p e))
    (equiv ξ₀)).2 ?_
  intro x
  have htrans := @Functor.IsCovering.fiberTranslationMulAction_isPretransitive _ _ _ _ _
    (FundamentalGroupoid.instIsConnected (X := E)) covering b
  obtain ⟨δ, hδ⟩ := (@MulAction.isPretransitive_iff_base _ _ _
    (Functor.IsCovering.fiberTranslationMulAction covering b) ξ₀).1 htrans (equiv.symm x)
  let δinv : b ⟶ b := δ⁻¹
  let γ : FundamentalGroup B (p e) := FundamentalGroup.fromPath δinv
  refine ⟨γ, ?_⟩
  change hp.fiberTranslationMap γ.toPath (equiv ξ₀) = x
  rw [← hp.fundamentalGroupoidMapFiberEquiv_fiberTranslation (p e) γ ξ₀]
  have hmove : Functor.IsCovering.fiberTranslationMap covering δinv ξ₀ = equiv.symm x :=
    (Functor.vertexGroupAction_smul_eq_map_inv
      (Functor.IsCovering.fiberTranslationFunctor covering) b δ ξ₀).symm.trans hδ
  exact (congrArg equiv hmove).trans (equiv.apply_symm_apply x)

/-- The stabilizer of the distinguished fiber point `e` under monodromy is the image of
`q_* : π₁(E, e) → π₁(B, p e)`. A loop fixes that point exactly when its lift based at
`e` is a loop. -/
theorem fiberMonodromyMulAction_stabilizer_eq_fundamentalGroupRange
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    @MulAction.stabilizer (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
      (fiberMonodromyMulAction hp (p e)) ⟨e, rfl⟩ = (FundamentalGroup.map p e).range := by
  let b := FundamentalGroupoid.mk (p e)
  let covering := hp.fundamentalGroupoidMap_isCovering
  let ξ₀ : hp.fundamentalGroupoidMap.Fiber b := ⟨FundamentalGroupoid.mk e, rfl⟩
  let equiv := hp.fundamentalGroupoidMapFiberEquiv (p e)
  have hbase : equiv ξ₀ = (⟨e, rfl⟩ : p ⁻¹' {p e}) := by
    apply Subtype.ext
    rfl
  ext γ
  let δ : b ⟶ b := γ.toPath
  have hinv : (γ⁻¹).toPath = δ⁻¹ := rfl
  have hfixed :
      hp.fiberTranslationMap γ.toPath (equiv ξ₀) = equiv ξ₀ ↔
        δ⁻¹ ∈ @MulAction.stabilizer (b ⟶ b) (hp.fundamentalGroupoidMap.Fiber b) _
          (Functor.IsCovering.fiberTranslationMulAction covering b) ξ₀ := by
    rw [← hp.fundamentalGroupoidMapFiberEquiv_fiberTranslation (p e) γ ξ₀, equiv.injective.eq_iff]
    have htranslation :
        (Functor.IsCovering.fiberTranslationMulAction covering b).smul δ⁻¹ ξ₀ =
          Functor.IsCovering.fiberTranslationMap covering δ ξ₀ := by
      have h := Functor.vertexGroupAction_smul_eq_map_inv
        (Functor.IsCovering.fiberTranslationFunctor covering) b δ⁻¹ ξ₀
      rw [inv_inv] at h
      exact h
    change Functor.IsCovering.fiberTranslationMap covering δ ξ₀ = ξ₀ ↔
      (Functor.IsCovering.fiberTranslationMulAction covering b).smul δ⁻¹ ξ₀ = ξ₀
    exact (congrArg (fun x ↦ x = ξ₀) htranslation.symm).to_iff
  change hp.fiberTranslationMap γ.toPath (⟨e, rfl⟩ : p ⁻¹' {p e}) = ⟨e, rfl⟩ ↔ _
  have hstab :
      @MulAction.stabilizer (b ⟶ b) (hp.fundamentalGroupoidMap.Fiber b) _
        (Functor.IsCovering.fiberTranslationMulAction covering b) ξ₀ =
          (hp.fundamentalGroupoidMap.mapVertexGroup (FundamentalGroupoid.mk e)).range :=
    Functor.IsCovering.fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range
      covering (FundamentalGroupoid.mk e)
  rw [← hbase, hfixed, hstab]
  calc
    δ⁻¹ ∈ (hp.fundamentalGroupoidMap.mapVertexGroup (FundamentalGroupoid.mk e)).range ↔
        γ⁻¹ ∈ (FundamentalGroup.map p e).range := by
      rw [← hinv]
      exact (mem_fundamentalGroup_range_iff_toPath_mem_mapVertexGroup_range hp e γ⁻¹).symm
    _ ↔ γ ∈ (FundamentalGroup.map p e).range := Subgroup.inv_mem_iff _

end

end IsPathConnectedCoveringMap
