/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.Covering.Lifting
public import Mathlib.CategoryTheory.Category.Cat
import ReasLib.Algebra.Group.Action.Stabilizer
import ReasLib.CategoryTheory.Functor.VertexGroup

/-!
# Morphisms of groupoid coverings

A morphism over the base restricts to maps on fibers that commute with
translation along base arrows. When the source covering has connected total
groupoid, restriction to a single fiber gives a bijection between covering
morphisms and maps equivariant for the base vertex group.

For a connected source over the base and a covering as target, a morphism
sending one chosen fiber point to another exists uniquely exactly when the
source vertex-group image is contained in the target image. For connected
coverings, equality of these subgroups characterizes isomorphisms. A connected
universal covering has trivial vertex-group image, so it admits a unique
point-preserving map to any covering with a chosen point over the same base
object.
-/

/- Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

public section

universe u v

open CategoryTheory
open CategoryTheory.Groupoid.CategoryTheory

namespace CategoryTheory.Functor.IsCovering

variable {E E' B : Type u} [Groupoid.{v} E] [Groupoid.{v} E'] [Groupoid.{v} B]
variable {p : E ⥤ B} {p' : E' ⥤ B}

/-- For a connected groupoid `E`, a functor `p : E ⥤ B`, a covering functor
`p' : E' ⥤ B`, and chosen points `e` and `e'` of the fibers over the same base object `b`, there
exists a unique map of coverings
`h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom` with `h.left.toFunctor.obj e.1 = e'.1` exactly
when the image of the vertex group at `e.1` under `p` is contained in the image of the vertex
group at `e'.1` under `p'`, both viewed as subgroups of `π(B,b)`. -/
-- Proof sketch: specialize `existsUnique_lift_iff_mapVertexGroup_range_le` to the functor
-- `f := p` and the base object `e.1`, then package the resulting lift functor as a morphism in
-- `Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom`. The chosen point `e'` lies over `p.obj e.1 = b`,
-- so the subgroup condition is exactly the inclusion of `p(π(E,e.1))` into
-- `p'(π(E',e'.1))` inside `π(B,b)`.
theorem existsUnique_map_iff_mapVertexGroup_range_le
    [connected : IsConnected E] (hp' : Functor.IsCovering p') (b : B)
    (e : p.Fiber b) (e' : p'.Fiber b) :
    (∃! h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom,
      let g : E ⥤ E' := h.left.toFunctor
      g.obj e.1 = e'.1) ↔
      e.2 ▸ (Functor.mapVertexGroup p e.1).range ≤
        e'.2 ▸ (Functor.mapVertexGroup p' e'.1).range := by
  rcases e with ⟨e, rfl⟩
  constructor
  · rintro ⟨h, hh, huniq⟩
    refine (existsUnique_lift_iff_mapVertexGroup_range_le hp' e e').mp ?_
    refine ⟨h.left.toFunctor, ?_, ?_⟩
    · refine ⟨?_, by simpa using hh⟩
      exact congrArg (fun F ↦ F.toFunctor) (Over.w h)
    · intro g hg
      have hhg :
          Over.homMk g.toCatHom (congrArg Functor.toCatHom hg.1) = h :=
        huniq (Over.homMk g.toCatHom (congrArg Functor.toCatHom hg.1))
          (by simpa using hg.2)
      exact congrArg (fun k ↦ k.left.toFunctor) hhg
  · intro hsub
    rcases (existsUnique_lift_iff_mapVertexGroup_range_le hp' e e').mpr hsub with
      ⟨g, hg, huniq⟩
    refine ⟨Over.homMk g.toCatHom (congrArg Functor.toCatHom hg.1), ?_, ?_⟩
    · simpa using hg.2
    · intro h hh
      apply Over.OverMorphism.ext
      exact congrArg Functor.toCatHom <|
        huniq h.left.toFunctor
          ⟨by exact congrArg (fun F ↦ F.toFunctor) (Over.w h), by simpa using hh⟩

/-- For covering functors `p` and `p'` with `E` connected and `E'` preconnected, a morphism
`h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom` over `B` sending `e` to `e'` is an isomorphism of
coverings exactly when the image subgroups `p(π(E,e.1))` and `p'(π(E',e'.1))` coincide inside
`π(B,b)`. -/
-- Proof sketch: if `h` is an isomorphism, use the induced inverse map of coverings and
-- apply the vertex-group image inclusion to both morphisms. Conversely,
-- equality gives a reverse map of coverings by the based uniqueness criterion.
-- The target groupoid is connected because it is preconnected and contains `e'.1`.
-- Uniqueness of based endomorphisms forces both composites to be identities.
theorem isIso_map_iff_mapVertexGroup_range_eq
    [IsConnected E] [IsPreconnected E']
    (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p') (b : B)
    (e : p.Fiber b) (e' : p'.Fiber b)
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom)
    (hh : let g : E ⥤ E' := h.left.toFunctor
      g.obj e.1 = e'.1) :
    IsIso h ↔
      e.2 ▸ (Functor.mapVertexGroup p e.1).range =
        e'.2 ▸ (Functor.mapVertexGroup p' e'.1).range := by
  rcases e with ⟨e, rfl⟩
  constructor
  · intro hIso
    obtain ⟨g, hcomp, _hinvComp⟩ := hIso.out
    let hF : E ⥤ E' := h.left.toFunctor
    let gF : E' ⥤ E := g.left.toFunctor
    have hhF : hF.obj e = e'.1 := by
      simpa [hF] using hh
    -- The inverse over-morphism sends the chosen target point back to the chosen source point.
    have hgF : gF.obj e'.1 = e := by
      have hpoint : gF.obj (hF.obj e) = e := by
        exact congrArg
          (fun k : Over.mk p.toCatHom ⟶ Over.mk p.toCatHom ↦
            k.left.toFunctor.obj e) hcomp
      simpa [hF, gF, hhF] using hpoint
    -- Apply the lifting criterion to `h`.
    have hhOver : hF ⋙ p' = p := by
      exact congrArg (fun F ↦ F.toFunctor) (Over.w h)
    have hle :
        (Functor.mapVertexGroup p e).range ≤
          e'.2 ▸ (Functor.mapVertexGroup p' e'.1).range :=
      Functor.mapVertexGroup_range_le_of_lift
        (p := p') (f := p) (g := hF) e e' hhOver hhF
    -- Apply the same criterion to the inverse morphism.
    have hgOver : gF ⋙ p = p' := by
      exact congrArg (fun F ↦ F.toFunctor) (Over.w g)
    have hle'₀ :
        (Functor.mapVertexGroup p' e'.1).range ≤
          e'.2.symm ▸ (Functor.mapVertexGroup p e).range :=
      Functor.mapVertexGroup_range_le_of_lift
        (p := p) (f := p') (g := gF) e'.1 ⟨e, e'.2.symm⟩ hgOver hgF
    have hle' :
        e'.2 ▸ (Functor.mapVertexGroup p' e'.1).range ≤
          (Functor.mapVertexGroup p e).range := by
      intro γ hγ
      have hγ' :
          eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm ∈
            (Functor.mapVertexGroup p' e'.1).range := by
        exact (Functor.mem_transport_mapVertexGroup_range_iff e'.2 γ).1 hγ
      have hγ'' :
          eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm ∈
            e'.2.symm ▸ (Functor.mapVertexGroup p e).range :=
        hle'₀ hγ'
      have hγ''' :
          eqToHom e'.2.symm ≫
              (eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm) ≫
              eqToHom e'.2 ∈
            (Functor.mapVertexGroup p e).range := by
        exact
          (Functor.mem_transport_mapVertexGroup_range_iff e'.2.symm
            (eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm)).1 hγ''
      simpa [Category.assoc] using hγ'''
    exact le_antisymm hle hle'
  · intro hEq
    have connected' : IsConnected E' :=
      { toIsPreconnected := inferInstance, is_nonempty := ⟨e'.1⟩ }
    obtain ⟨g, hg, _huniqg⟩ :=
      (existsUnique_map_iff_mapVertexGroup_range_le
        (p := p') (p' := p) (connected := connected') hp (p.obj e) e' ⟨e, rfl⟩).2 hEq.symm.le
    let hF : E ⥤ E' := h.left.toFunctor
    let gF : E' ⥤ E := g.left.toFunctor
    have hhF : hF.obj e = e'.1 := by
      simpa [hF] using hh
    have hgF : gF.obj e'.1 = e := by
      simpa [gF] using hg
    -- The source-side composite fixes the chosen source point, so uniqueness forces identity.
    let hgFcomp : E ⥤ E := (h ≫ g).left.toFunctor
    have hhg : hgFcomp.obj e = e := by
      change gF.obj (hF.obj e) = e
      simpa [hhF] using hgF
    obtain ⟨_, _, huniqk⟩ :=
      (existsUnique_map_iff_mapVertexGroup_range_le
        (p := p) (p' := p) hp (p.obj e) ⟨e, rfl⟩ ⟨e, rfl⟩).2 le_rfl
    have h_comp_g : h ≫ g = 𝟙 _ :=
      (huniqk (h ≫ g) (by simpa [hgFcomp] using hhg)).trans (huniqk (𝟙 _) rfl).symm
    -- The target-side composite fixes the chosen target point, so uniqueness gives the other identity.
    let ghFcomp : E' ⥤ E' := (g ≫ h).left.toFunctor
    have hgh : ghFcomp.obj e'.1 = e'.1 := by
      change hF.obj (gF.obj e'.1) = e'.1
      simpa [hgF] using hhF
    obtain ⟨_, _, huniqk'⟩ :=
      (existsUnique_map_iff_mapVertexGroup_range_le
        (p := p') (p' := p') (connected := connected') hp' (p.obj e) e' e').2 le_rfl
    have g_comp_h : g ≫ h = 𝟙 _ :=
      (huniqk' (g ≫ h) (by simpa [ghFcomp] using hgh)).trans (huniqk' (𝟙 _) rfl).symm
    exact ⟨⟨g, h_comp_g, g_comp_h⟩⟩

/-- A morphism over `B` sends the fiber of `p` over `b` into the fiber of `p'` over `b`. -/
-- Evaluate the commuting triangle at the chosen fiber point and use its defining equality.
theorem mapOfCoverings_obj_mem_fiber {b : B}
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom) (e : p.Fiber b) :
    let g : E ⥤ E' := h.left.toFunctor
    p'.obj (g.obj e.1) = b := by
  let g : E ⥤ E' := h.left.toFunctor
  have hgOver : g ⋙ p' = p :=
    congrArg (fun F ↦ F.toFunctor) (Over.w h)
  have hObj : p'.obj (g.obj e.1) = p.obj e.1 :=
    congrArg (fun F : E ⥤ B ↦ F.obj e.1) hgOver
  exact hObj.trans e.2

/-- Restriction of a map of coverings over `B` to the fiber over `b`. -/
@[expose] def mapOfCoveringsToFiberFun (b : B)
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom) :
    p.Fiber b → p'.Fiber b :=
  let g : E ⥤ E' := h.left.toFunctor
  fun e ↦ ⟨g.obj e.1, mapOfCoverings_obj_mem_fiber h e⟩

/-- Restricting the identity over-morphism of `p` to the fiber over `b` gives the identity map. -/
theorem mapOfCoveringsToFiberFun_id (b : B) :
    mapOfCoveringsToFiberFun (p := p) b (𝟙 (Over.mk p.toCatHom)) = id := by
  funext x
  -- The identity over-morphism acts trivially on the chosen fiber point.
  apply Subtype.ext
  rfl

/-- Restricting a composite of over-endomorphisms of `p` to the fiber over `b` gives the
composite of their restrictions in the same order. -/
theorem mapOfCoveringsToFiberFun_comp (b : B)
    (h₁ h₂ : Over.mk p.toCatHom ⟶ Over.mk p.toCatHom) :
    mapOfCoveringsToFiberFun (p := p) b (h₁ ≫ h₂) =
      mapOfCoveringsToFiberFun (p := p) b h₂ ∘ mapOfCoveringsToFiberFun (p := p) b h₁ := by
  funext x
  -- Composition in the over-category composes the underlying functors on fiber points.
  apply Subtype.ext
  rfl

/-- Restriction of a map of coverings commutes with fiber translation along any base arrow. -/
-- A map over the base sends the chosen lift to the lift with the same projection and the
-- prescribed source in the target covering. Comparing endpoints proves the claim.
theorem mapOfCoveringsToFiberFun_natural
    (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p') {b b' : B}
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom) (f : b ⟶ b') (e : p.Fiber b) :
    mapOfCoveringsToFiberFun b' h (fiberTranslationMap hp f e) =
      fiberTranslationMap hp' f (mapOfCoveringsToFiberFun b h e) := by
  rcases e with ⟨e, rfl⟩
  let g : E ⥤ E' := h.left.toFunctor
  have hgOver : g ⋙ p' = p :=
    congrArg (fun F ↦ F.toFunctor) (Over.w h)
  have hbase : p'.obj (g.obj e) = p.obj e :=
    congrArg (fun F : E ⥤ B ↦ F.obj e) hgOver
  let x : p'.Fiber (p.obj e) := ⟨g.obj e, hbase⟩
  let u : Under e := starLift hp f ⟨e, rfl⟩
  let v : Under (g.obj e) := starLift hp' f x
  have hright : p'.obj (g.obj u.right) = p.obj u.right :=
    congrArg (fun F : E ⥤ B ↦ F.obj u.right) hgOver
  have hu : p.map u.hom = f ≫ eqToHom (starLift_obj hp f ⟨e, rfl⟩).symm := by
    simpa only [eqToHom_refl, Category.id_comp] using starLift_hom_over hp f ⟨e, rfl⟩
  have hmor : p'.map (g.map u.hom) = eqToHom hbase ≫ p.map u.hom ≫ eqToHom hright.symm :=
    Functor.congr_hom hgOver u.hom
  have hpostv : (Under.post p').obj v = Under.mk (eqToHom hbase ≫ f) :=
    (starLift_post_eq hp' f x).trans (fiber_transport_under_mk f x)
  have hpostu : (Under.post p').obj ((Under.post g).obj u) =
      Under.mk (eqToHom hbase ≫ f) := by
    change Under.mk (p'.map (g.map u.hom)) = Under.mk (eqToHom hbase ≫ f)
    rw [hmor, hu]
    simpa only [Category.assoc, eqToHom_trans] using
      under_mk_comp_eqToHom (eqToHom hbase ≫ f)
        ((starLift_obj hp f ⟨e, rfl⟩).symm.trans hright.symm)
  have hstar : (Under.post g).obj u = v :=
    (hp'.star_bijective (g.obj e)).injective (hpostu.trans hpostv.symm)
  apply Subtype.ext
  change g.obj u.right = v.right
  exact congrArg Comma.right hstar

/-- Restriction to the fiber over `b` commutes with the vertex-group action, which
translates fiber points along inverse loops. -/
theorem mapOfCoveringsToFiberFun_comm
    (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p') (b : B)
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom) (γ : b ⟶ b) (e : p.Fiber b) :
    mapOfCoveringsToFiberFun b h ((fiberTranslationMulAction hp b).smul γ e) =
      (fiberTranslationMulAction hp' b).smul γ (mapOfCoveringsToFiberFun b h e) := by
  change mapOfCoveringsToFiberFun b h (fiberTranslationMap hp γ⁻¹ e) =
    fiberTranslationMap hp' γ⁻¹ (mapOfCoveringsToFiberFun b h e)
  exact mapOfCoveringsToFiberFun_natural hp hp' h γ⁻¹ e

/-- Restriction to the fiber over `b` as a bundled equivariant map for the two
fiber-translation actions. -/
@[expose] def mapOfCoveringsToFiber (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p')
    (b : B) (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom) :
    @MulActionHom (b ⟶ b) (b ⟶ b) id (p.Fiber b) (fiberTranslationMulAction hp b).toSMul
      (p'.Fiber b) (fiberTranslationMulAction hp' b).toSMul :=
  @MulActionHom.mk _ _ id _ (fiberTranslationMulAction hp b).toSMul
    _ (fiberTranslationMulAction hp' b).toSMul
    (mapOfCoveringsToFiberFun b h) (mapOfCoveringsToFiberFun_comm hp hp' b h)

/-- Evaluating the bundled equivariant restriction gives the underlying restriction
on fiber points. -/
theorem mapOfCoveringsToFiber_apply
    (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p') (b : B)
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom) (e : p.Fiber b) :
    mapOfCoveringsToFiber hp hp' b h e = mapOfCoveringsToFiberFun b h e := rfl

/-- If `E` is connected, restriction to the fiber over `b` gives a bijection between
maps of coverings from `E` to `E'` over `B` and equivariant maps from `p.Fiber b` to
`p'.Fiber b` for the vertex group `b ⟶ b`. -/
-- Based uniqueness gives injectivity. For surjectivity, equivariance gives stabilizer
-- inclusion at a chosen point. The stabilizer formula turns this into the vertex-group
-- image inclusion needed for based existence, and pretransitivity propagates agreement.
theorem mapOfCoveringsToFiber_bijective [IsConnected E]
    (hp : Functor.IsCovering p) (hp' : Functor.IsCovering p') (b : B) :
    Function.Bijective (mapOfCoveringsToFiber hp hp' b) := by
  constructor
  · intro h₁ h₂ hEq
    obtain ⟨e, rfl⟩ := hp.obj_surjective b
    let x : p.Fiber (p.obj e) := ⟨e, rfl⟩
    let x' : p'.Fiber (p.obj e) := mapOfCoveringsToFiber hp hp' (p.obj e) h₁ x
    let g₁ : E ⥤ E' := h₁.left.toFunctor
    have hg₁ : g₁ ⋙ p' = p :=
      congrArg (fun F ↦ F.toFunctor) (Over.w h₁)
    have hh₁ : g₁.obj x.1 = x'.1 := rfl
    have hle : (Functor.mapVertexGroup p x.1).range ≤
        x'.2 ▸ (Functor.mapVertexGroup p' x'.1).range :=
      Functor.mapVertexGroup_range_le_of_lift x.1 x' hg₁ hh₁
    obtain ⟨_, _, huniq⟩ :=
      (existsUnique_map_iff_mapVertexGroup_range_le hp' (p.obj e) x x').2 hle
    have hh₂ : h₂.left.toFunctor.obj x.1 = x'.1 :=
      congrArg Subtype.val (DFunLike.congr_fun hEq.symm x)
    exact (huniq h₁ hh₁).trans (huniq h₂ hh₂).symm
  · intro φ
    obtain ⟨e, he⟩ := hp.obj_surjective b
    let x : p.Fiber b := ⟨e, he⟩
    have hsub : x.2 ▸ (Functor.mapVertexGroup p x.1).range ≤
        (φ x).2 ▸ (Functor.mapVertexGroup p' (φ x).1).range := by
      rw [← fiberTranslation_stabilizer_eq_mapVertexGroup_range hp x,
        ← fiberTranslation_stabilizer_eq_mapVertexGroup_range hp' (φ x)]
      exact @MulActionHom.stabilizer_le _ _ _ _ (fiberTranslationMulAction hp b)
        (fiberTranslationMulAction hp' b) φ x
    obtain ⟨hcov, hhcov, _⟩ := (existsUnique_map_iff_mapVertexGroup_range_le hp' b x (φ x)).2 hsub
    refine ⟨hcov, DFunLike.ext _ _ fun y ↦ ?_⟩
    have hhx : mapOfCoveringsToFiber hp hp' b hcov x = φ x := Subtype.ext hhcov
    obtain ⟨γ, hγ⟩ := (@MulAction.isPretransitive_iff_base _ _ _
      (fiberTranslationMulAction hp b) x).1 (fiberTranslationMulAction_isPretransitive hp b) y
    rw [← hγ]
    calc
      mapOfCoveringsToFiber hp hp' b hcov ((fiberTranslationMulAction hp b).smul γ x) =
          (fiberTranslationMulAction hp' b).smul γ (mapOfCoveringsToFiber hp hp' b hcov x) :=
        mapOfCoveringsToFiberFun_comm hp hp' b hcov γ x
      _ = (fiberTranslationMulAction hp' b).smul γ (φ x) := by rw [hhx]
      _ = φ ((fiberTranslationMulAction hp b).smul γ x) :=
        (@MulActionHom.map_smul' _ _ id _ (fiberTranslationMulAction hp b).toSMul
          _ (fiberTranslationMulAction hp' b).toSMul φ γ x).symm

end CategoryTheory.Functor.IsCovering

namespace CategoryTheory.Functor.IsUniversalCovering

variable {E E' B : Type u} [Groupoid.{v} E] [Groupoid.{v} E'] [Groupoid.{v} B]
variable {p : E ⥤ B} {p' : E' ⥤ B} {e : E}

/-- If `E` is connected and `p` is universal at `e`, then for any covering functor `p'` and
chosen point `e'` in its fiber over `p.obj e`, there is a unique morphism over `B` sending
`e` to `e'.1`. -/
theorem existsUnique_pointPreservingHom [IsConnected E]
    (hp : Functor.IsUniversalCovering p e) (hp' : Functor.IsCovering p')
    (e' : p'.Fiber (p.obj e)) :
    ∃! h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom, h.left.toFunctor.obj e = e'.1 := by
  refine (IsCovering.existsUnique_map_iff_mapVertexGroup_range_le
    hp' (p.obj e) ⟨e, rfl⟩ e').2 ?_
  change (Functor.mapVertexGroup p e).range ≤
    e'.2 ▸ (Functor.mapVertexGroup p' e'.1).range
  rw [hp.mapVertexGroup_range_eq_bot]
  exact bot_le

/-- Suppose `E` is connected, `E'` is preconnected, and `p` and `p'` are universal covering
functors at `e` and `e'.1` respectively, where `e'` lies over `p.obj e`. Every morphism
over `B` sending `e` to `e'.1` is an isomorphism in the over category. -/
theorem isIso_pointPreservingHom [IsConnected E] [IsPreconnected E']
    (hp : Functor.IsUniversalCovering p e)
    (e' : p'.Fiber (p.obj e)) (hp'univ : Functor.IsUniversalCovering p' e'.1)
    (h : Over.mk p.toCatHom ⟶ Over.mk p'.toCatHom)
    (hh : h.left.toFunctor.obj e = e'.1) :
    IsIso h := by
  refine (IsCovering.isIso_map_iff_mapVertexGroup_range_eq
    hp.isCovering hp'univ.isCovering (p.obj e) ⟨e, rfl⟩ e' h hh).2 ?_
  change (Functor.mapVertexGroup p e).range =
    e'.2 ▸ (Functor.mapVertexGroup p' e'.1).range
  have transport_bot {a b : B} (hab : a = b) :
      (hab ▸ (⊥ : Subgroup (a ⟶ a))) = (⊥ : Subgroup (b ⟶ b)) := by
    cases hab
    rfl
  rw [hp.mapVertexGroup_range_eq_bot, hp'univ.mapVertexGroup_range_eq_bot, transport_bot]

end CategoryTheory.Functor.IsUniversalCovering

end
