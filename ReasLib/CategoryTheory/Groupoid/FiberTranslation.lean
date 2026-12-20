/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.Covering
public import ReasLib.CategoryTheory.Functor.GroupoidAction
public import ReasLib.Algebra.GroupAction.Transitivity
public import ReasLib.Algebra.Group.Action.QuotientStabilizer
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Fiber translation for groupoid coverings

`CategoryTheory.Functor.IsCovering.fiberTranslationFunctor` sends a base object
to its fiber and sends a base arrow to the map that takes each point to the
endpoint of the unique lift starting there. Each such map is a bijection, so
the fibers have the same cardinality over a connected base.

The base vertex group acts on the fiber by translation along inverse loops.
The stabilizer of a fiber point is the image of its vertex group upstairs,
viewed as a subgroup of the base vertex group. When the total groupoid is
connected, the action is transitive, and the fiber identifies with the left
cosets of this image. Regularity at a chosen point is equivalent to normality
of its stabilizer. With connected total groupoid, universality is equivalent
to the action being free and transitive.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

open CategoryTheory
open scoped Cardinal Pointwise

namespace CategoryTheory.Functor.IsCovering

variable {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
variable {p : E ⥤ B}

/-- The canonical equivalence on stars induced by a covering functor at an object. -/
noncomputable def starEquiv (hp : Functor.IsCovering p) (e : E) :
    Under e ≃ Under (p.obj e) :=
  Equiv.ofBijective ((Under.post p : Under e ⥤ Under (p.obj e)).obj) (hp.star_bijective e)

/-- The lifted star object over a base arrow starting at a chosen point of the fiber. -/
noncomputable def starLift (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b')
    (x : p.Fiber b) : Under x.1 :=
  (starEquiv hp x.1).symm (x.2.symm ▸ (Under.mk f : Under b))

/-- Transporting the base arrow into the corresponding under object
over a chosen fiber point yields the expected `Under.mk` term. -/
lemma fiber_transport_under_mk {b b' : B} (f : b ⟶ b') (x : p.Fiber b) :
    x.2.symm ▸ (Under.mk f : Under b) = Under.mk (eqToHom x.2 ≫ f) := by
  -- Normalize the fiber witness so the transport becomes the identity transport.
  rcases x with ⟨e, h⟩
  change p.obj e = b at h
  subst b
  simp

/-- Applying `Under.post p` to the chosen lift recovers the transported
base arrow in the target star. -/
lemma starLift_post_eq (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b') (x : p.Fiber b) :
    (Under.post p).obj (starLift hp f x) = x.2.symm ▸ (Under.mk f : Under b) := by
  -- `starLift` was defined by applying the inverse star equivalence to this transported arrow.
  change (starEquiv hp x.1) (starLift hp f x) = x.2.symm ▸ (Under.mk f : Under b)
  rw [starLift]
  exact (starEquiv hp x.1).apply_symm_apply _

/-- The target of the chosen lifted star object lies over the codomain of the base arrow. -/
-- Proof sketch: apply `(starEquiv hp x.1).apply_symm_apply` to the transported object
-- `Under.mk f`, then read off the equality of right endpoints after transporting along `x.2`.
theorem starLift_obj (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b')
    (x : p.Fiber b) : p.obj (starLift hp f x).right = b' := by
  have h := starLift_post_eq hp f x
  rw [fiber_transport_under_mk] at h
  exact congrArg Under.right h

/-- The chosen lift of an identity arrow from a basepoint is the
identity star object. -/
private lemma starLift_id_eq (hp : Functor.IsCovering p) (e : E) :
    starLift hp (𝟙 (p.obj e)) ⟨e, rfl⟩ = Under.mk (𝟙 e) := by
  -- Compare the two candidates after applying the injective star map.
  apply (hp.star_bijective e).injective
  calc
    (Under.post p).obj (starLift hp (𝟙 (p.obj e)) ⟨e, rfl⟩) =
        Under.mk (𝟙 (p.obj e)) := by
      simpa using starLift_post_eq hp (𝟙 (p.obj e)) ⟨e, rfl⟩
    _ = (Under.post p).obj (Under.mk (𝟙 e)) := by
      change Under.mk (𝟙 (p.obj e)) = Under.mk (p.map (𝟙 e))
      rw [p.map_id]

/-- The image of the chosen lift under `p` is the original base
arrow, with the source and target adjusted by the fiber witnesses. -/
lemma starLift_hom_over (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b') (x : p.Fiber b) :
    p.map (starLift hp f x).hom =
      eqToHom x.2 ≫ f ≫ eqToHom (starLift_obj hp f x).symm := by
  have h := starLift_post_eq hp f x
  rw [fiber_transport_under_mk] at h
  have hw := Under.w (eqToHom h)
  rw [Under.eqToHom_right] at hw
  change p.map (starLift hp f x).hom ≫ eqToHom (starLift_obj hp f x) =
    eqToHom x.2 ≫ f at hw
  simpa only [Category.assoc] using (comp_eqToHom_iff (starLift_obj hp f x) _ _).mp hw

/-- Postcomposing a morphism in an under category with the
`eqToHom` coming from a codomain equality does not change the corresponding under object. -/
lemma under_mk_comp_eqToHom {X Y Z : B} (m : X ⟶ Y) (h : Y = Z) :
    Under.mk (m ≫ eqToHom h) = Under.mk m := by
  -- Collapse the codomain transport by reducing to the reflexive case.
  cases h
  simp

/-- Lifting a composite from a basepoint lands at the same endpoint
as first lifting the first arrow and then lifting the second from the intermediate endpoint. -/
private lemma starLift_comp_endpoint_eq (hp : Functor.IsCovering p) {e : E} {b₂ b₃ : B}
    (f : p.obj e ⟶ b₂) (g : b₂ ⟶ b₃) :
    (starLift hp (f ≫ g) ⟨e, rfl⟩).right =
      (starLift hp g ⟨(starLift hp f ⟨e, rfl⟩).right, starLift_obj hp f ⟨e, rfl⟩⟩).right := by
  let u := starLift hp f ⟨e, rfl⟩
  let v := starLift hp g ⟨u.right, starLift_obj hp f ⟨e, rfl⟩⟩
  let a : p.obj u.right = b₂ := by
    simpa [u] using starLift_obj hp f ⟨e, rfl⟩
  let b : p.obj v.right = b₃ := by
    simpa [u, v] using starLift_obj hp g ⟨u.right, a⟩
  have hu : p.map u.hom = f ≫ eqToHom a.symm := by
    -- Normalize the first chosen lift to the base arrow `f`.
    simpa [u, a] using starLift_hom_over hp f ⟨e, rfl⟩
  have hv : p.map v.hom = eqToHom a ≫ g ≫ eqToHom b.symm := by
    -- Normalize the second chosen lift to the base arrow `g`.
    simpa [u, v, a, b] using starLift_hom_over hp g ⟨u.right, a⟩
  have hmorph : p.map u.hom ≫ p.map v.hom = f ≫ g ≫ eqToHom b.symm := by
    -- Compose the normalized lifts and cancel the middle transport.
    rw [hu]
    calc
      (f ≫ eqToHom a.symm) ≫ p.map v.hom =
          (f ≫ eqToHom a.symm) ≫ (eqToHom a ≫ g ≫ eqToHom b.symm) := by
        exact congrArg (fun k ↦ (f ≫ eqToHom a.symm) ≫ k) hv
      _ = f ≫ g ≫ eqToHom b.symm := by
        simp [Category.assoc]
  have hpost_explicit : (Under.post p).obj (Under.mk (u.hom ≫ v.hom)) = Under.mk (f ≫ g) := by
    -- The explicit composite lift maps to the same transported under object as `f ≫ g`.
    calc
      (Under.post p).obj (Under.mk (u.hom ≫ v.hom)) =
          Under.mk (p.map u.hom ≫ p.map v.hom) := by
        change Under.mk (p.map (u.hom ≫ v.hom)) = Under.mk (p.map u.hom ≫ p.map v.hom)
        rw [p.map_comp]
      _ = Under.mk (f ≫ g ≫ eqToHom b.symm) := by
        exact congrArg Under.mk hmorph
      _ = Under.mk (f ≫ g) := by
        simpa [Category.assoc] using under_mk_comp_eqToHom (f ≫ g) b.symm
  have hpost_lift : (Under.post p).obj (starLift hp (f ≫ g) ⟨e, rfl⟩) = Under.mk (f ≫ g) := by
    -- The chosen lift of `f ≫ g` maps to the same under object by construction.
    simpa using starLift_post_eq hp (f ≫ g) ⟨e, rfl⟩
  have hstar : starLift hp (f ≫ g) ⟨e, rfl⟩ = Under.mk (u.hom ≫ v.hom) := by
    -- Injectivity of the star map identifies the chosen composite lift with the explicit one.
    apply (hp.star_bijective e).injective
    exact hpost_lift.trans hpost_explicit.symm
  -- Project the equality of lifts to their endpoints.
  simpa [u, v] using congrArg Comma.right hstar

/-- The fiber translation functor of a covering functor sends each object to its
fiber and each morphism to the target map of the unique lifted arrow starting at each point of that
fiber. -/
noncomputable def fiberTranslationFunctor (hp : Functor.IsCovering p) : B ⥤ Type u₁ where
  obj b := p.Fiber b
  map f := TypeCat.ofHom fun x ↦ ⟨(starLift hp f x).right, starLift_obj hp f x⟩
  map_id b := by
    ext x
    rcases x with ⟨e, rfl⟩
    -- The identity arrow lifts to the identity at the chosen basepoint.
    apply Subtype.ext
    change (starLift hp (𝟙 (p.obj e)) ⟨e, rfl⟩).right = e
    exact congrArg Comma.right (starLift_id_eq hp e)
  map_comp f g := by
    ext x
    rcases x with ⟨e, rfl⟩
    -- Compare the endpoint of the chosen lift of `f ≫ g` with the endpoint of the explicit
    -- composite lift obtained by first lifting `f` and then `g`.
    apply Subtype.ext
    exact starLift_comp_endpoint_eq hp f g

/-- Fiber translation along a base morphism sends a point to the endpoint of its lifted arrow. -/
noncomputable abbrev fiberTranslationMap (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b') :
    p.Fiber b → p.Fiber b' :=
  ((fiberTranslationFunctor hp).map f).hom

/-- The canonical vertex-group action on a fiber induced by fiber translation. -/
noncomputable abbrev fiberTranslationMulAction (hp : Functor.IsCovering p) (b : B) :
    MulAction (b ⟶ b) (p.Fiber b) :=
  Functor.vertexGroupAction (fiberTranslationFunctor hp) b

namespace fiberTranslationMulAction

/-- The fiber-translation action is pretransitive. -/
abbrev IsPretransitive (hp : Functor.IsCovering p) (b : B) : Prop :=
  @MulAction.IsPretransitive (b ⟶ b) (p.Fiber b) (fiberTranslationMulAction hp b).toSMul

/-- The fiber-translation action is transitive. -/
abbrev IsTransitive (hp : Functor.IsCovering p) (b : B) : Prop :=
  @MulAction.IsTransitive (b ⟶ b) (p.Fiber b) (fiberTranslationMulAction hp b).toSMul

/-- The fiber-translation action is free. -/
abbrev IsFree (hp : Functor.IsCovering p) (b : B) : Prop :=
  @IsCancelSMul (b ⟶ b) (p.Fiber b) (fiberTranslationMulAction hp b).toSMul

end fiberTranslationMulAction

/-- Fiber translation along an identity arrow is the identity map on the fiber. -/
theorem fiberTranslationMap_id (hp : Functor.IsCovering p) (b : B) :
    fiberTranslationMap hp (𝟙 b) = id := by
  funext x
  exact congrArg (fun k ↦ k.hom x) ((fiberTranslationFunctor hp).map_id b)

/-- Fiber translation along a composite is the composite of the corresponding fiber maps. -/
theorem fiberTranslationMap_comp (hp : Functor.IsCovering p) {b₁ b₂ b₃ : B} (f : b₁ ⟶ b₂)
    (g : b₂ ⟶ b₃) :
    fiberTranslationMap hp (f ≫ g) =
      fiberTranslationMap hp g ∘ fiberTranslationMap hp f :=
  by
    funext x
    exact congrArg (fun k ↦ k.hom x) ((fiberTranslationFunctor hp).map_comp f g)

/-- The fiber translation functor sends an object of the base groupoid to its fiber. -/
@[simp] theorem fiberTranslationFunctor_obj (hp : Functor.IsCovering p) (b : B) :
    (fiberTranslationFunctor hp).obj b = p.Fiber b := rfl

/-- The fiber translation functor acts on a morphism by fiber translation along that morphism. -/
@[simp] theorem fiberTranslationFunctor_map (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b') :
    (fiberTranslationFunctor hp).map f = TypeCat.ofHom (fiberTranslationMap hp f) := rfl

/-- The fiber translation functor applies to a point of the fiber by the corresponding fiber
translation map. -/
@[simp] theorem fiberTranslationFunctor_map_apply (hp : Functor.IsCovering p) {b b' : B}
    (f : b ⟶ b') (x : p.Fiber b) :
    ((fiberTranslationFunctor hp).map f).hom x = fiberTranslationMap hp f x := rfl

/-- For a covering functor of groupoids, fiber translation along a base morphism is a
bijection between the corresponding fibers. The translation functor sends the base morphism
to the underlying map of an isomorphism of types. -/
theorem fiberTranslationMap_bijective (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b') :
    Function.Bijective (fiberTranslationMap hp f) := by
  exact ((fiberTranslationFunctor hp).mapIso (asIso f)).toEquiv.bijective

/-- The fibers of a covering functor of groupoids over the endpoints of a base morphism
have the same cardinality, by the equivalence induced by fiber translation. -/
theorem fiber_cardinal_eq_of_hom (hp : Functor.IsCovering p) {b b' : B} (f : b ⟶ b') :
    #(p.Fiber b) = #(p.Fiber b') := by
  exact Cardinal.mk_congr ((fiberTranslationFunctor hp).mapIso (asIso f)).toEquiv

/-- For a covering functor of groupoids over a connected base groupoid, any two fibers have
the same cardinality. Connectedness supplies a morphism between their base objects. -/
theorem fiber_cardinal_eq [CategoryTheory.IsConnected B] (hp : Functor.IsCovering p) (b b' : B) :
    #(p.Fiber b) = #(p.Fiber b') := by
  let ⟨f⟩ := (inferInstance : Nonempty (b ⟶ b'))
  exact fiber_cardinal_eq_of_hom hp f

/-- For a covering functor, translation along the image of an arrow upstairs sends the
canonical fiber point of its source to the canonical fiber point of its target. -/
lemma fiberTranslationMap_map_eq_of_hom (hp : Functor.IsCovering p) {x y : E} (g : x ⟶ y) :
    fiberTranslationMap hp (p.map g) (⟨x, rfl⟩ : p.Fiber (p.obj x)) = ⟨y, rfl⟩ := by
  apply Subtype.ext
  -- Compare the chosen lift of `p.map g` with the actual arrow `g`.
  have hstar : starLift hp (p.map g) ⟨x, rfl⟩ = Under.mk g := by
    apply (hp.star_bijective x).injective
    calc
      (Under.post p).obj (starLift hp (p.map g) ⟨x, rfl⟩) = Under.mk (p.map g) := by
        simpa using starLift_post_eq hp (p.map g) ⟨x, rfl⟩
      _ = (Under.post p).obj (Under.mk g) := by
        rfl
  -- Equality of lifted under-objects identifies their endpoints.
  change (starLift hp (p.map g) ⟨x, rfl⟩).right = y
  simpa using congrArg Comma.right hstar

/-- Fiber translation along the morphism `eqToHom` of an object equality changes only the
witness that the canonical point lies in the specified fiber. -/
lemma fiberTranslationMap_eqToHom_basepoint (hp : Functor.IsCovering p) {x : E} {b : B}
    (h : p.obj x = b) :
    fiberTranslationMap hp (eqToHom h) (⟨x, rfl⟩ : p.Fiber (p.obj x)) = ⟨x, h⟩ := by
  -- After reducing to the reflexive case, fiber translation along the identity is trivial.
  cases h
  exact congrArg (fun f ↦ f (⟨x, rfl⟩ : p.Fiber (p.obj x))) (fiberTranslationMap_id hp (p.obj x))

/-- If the total groupoid of a covering functor is connected, the vertex group at each base
object acts transitively on its fiber by fiber translation. -/
-- Proof sketch: for points `x y` in the same fiber over `b`, connectedness of `E` gives a
-- morphism `g : x.1 ⟶ y.1`; its image under `p` is a loop at `b`, and lifting that loop from
-- `x` recovers `g`, so fiber translation sends `x` to `y`.
theorem fiberTranslationMulAction_isTransitive [CategoryTheory.IsConnected E]
    (hp : Functor.IsCovering p) (b : B) :
    fiberTranslationMulAction.IsTransitive hp b := by
  apply (@MulAction.isTransitive_iff_nonempty_pretransitive _ _ _
    (fiberTranslationMulAction hp b)).2
  obtain ⟨x, rfl⟩ := hp.obj_surjective b
  let x₀ : p.Fiber (p.obj x) := ⟨x, rfl⟩
  refine ⟨⟨x₀⟩, ?_⟩
  -- Use connectedness of `E` to reach every fiber point from the chosen basepoint upstairs.
  have hbase : ∀ y : p.Fiber (p.obj x), ∃ g : p.obj x ⟶ p.obj x,
      (fiberTranslationMulAction hp (p.obj x)).smul g x₀ = y := by
    rintro ⟨y, hy⟩
    obtain ⟨g⟩ := CategoryTheory.nonempty_hom_of_preconnected_groupoid x y
    let γ : p.obj x ⟶ p.obj x := eqToHom hy.symm ≫ p.map (CategoryTheory.Groupoid.inv g)
    refine ⟨γ, ?_⟩
    have hg : fiberTranslationMap hp (p.map g) x₀ = (⟨y, rfl⟩ : p.Fiber (p.obj y)) := by
      simpa [x₀] using (fiberTranslationMap_map_eq_of_hom (hp := hp) g)
    have htransport :
        fiberTranslationMap hp (eqToHom hy) (⟨y, rfl⟩ : p.Fiber (p.obj y)) = ⟨y, hy⟩ := by
      exact fiberTranslationMap_eqToHom_basepoint (hp := hp) hy
    have hcomp : fiberTranslationMap hp (p.map g ≫ eqToHom hy) x₀ = ⟨y, hy⟩ := by
      -- First follow the lifted arrow `g`, then transport the endpoint into the target fiber.
      rw [fiberTranslationMap_comp]
      simpa [Function.comp, hg] using htransport
    have hγinv : γ⁻¹ = p.map g ≫ eqToHom hy := by
      simp [γ]
    -- The action uses inverse loops, so the witness is the inverse of the image of `g`.
    have hsmul :
        (fiberTranslationMulAction hp (p.obj x)).smul γ x₀ = fiberTranslationMap hp γ⁻¹ x₀ :=
      Functor.vertexGroupAction_smul_eq_map_inv (fiberTranslationFunctor hp) (p.obj x) γ x₀
    rw [hγinv] at hsmul
    exact hsmul.trans hcomp
  exact (@MulAction.isPretransitive_iff_base _ _ _ (fiberTranslationMulAction hp (p.obj x))
    x₀).2 hbase

/-- For a covering functor with connected total groupoid, any point of a fiber is a translate
of any other point by the corresponding vertex group. -/
theorem fiberTranslationMulAction_isPretransitive [CategoryTheory.IsConnected E]
    (hp : Functor.IsCovering p) (b : B) :
    fiberTranslationMulAction.IsPretransitive hp b := by
  exact ((@MulAction.isTransitive_iff_nonempty_pretransitive _ _ _
    (fiberTranslationMulAction hp b)).1 (fiberTranslationMulAction_isTransitive hp b)).2

/-- A loop whose inverse translates a canonical fiber point to itself lies in the image of
the vertex group at the chosen point upstairs under the covering functor. -/
private theorem mapVertexGroup_mem_of_fiberTranslation_inv_basepoint_fixed
    (hp : Functor.IsCovering p) (e : E) {γ : p.obj e ⟶ p.obj e}
    (hγ : fiberTranslationMap hp γ⁻¹ (⟨e, rfl⟩ : p.Fiber (p.obj e)) = ⟨e, rfl⟩) :
    γ ∈ (Functor.mapVertexGroup p e).range := by
  let x₀ : p.Fiber (p.obj e) := ⟨e, rfl⟩
  let u := starLift hp γ⁻¹ x₀
  -- The fixed-point hypothesis forces the lifted arrow of `γ⁻¹` to end back at `e`.
  have hright : u.right = e := by
    exact congrArg Subtype.val hγ
  have hobj : starLift_obj hp γ⁻¹ x₀ = congrArg p.obj hright := by
    apply Subsingleton.elim
  have hloop : p.map (u.hom ≫ eqToHom hright) = γ⁻¹ := by
    -- Normalize the lift, then cancel the endpoint transport coming from `hright`.
    have hmap : p.map u.hom = γ⁻¹ ≫ eqToHom (congrArg p.obj hright).symm := by
      simpa [u, x₀, hobj] using starLift_hom_over hp γ⁻¹ x₀
    have hmapEqToHom : p.map (eqToHom hright) = eqToHom (congrArg p.obj hright) := by
      simpa using eqToHom_map p hright
    have hcancel :
        eqToHom (congrArg p.obj hright).symm ≫ p.map (eqToHom hright) = 𝟙 (p.obj e) := by
      rw [hmapEqToHom]
      simp
    calc
      p.map (u.hom ≫ eqToHom hright) = p.map u.hom ≫ p.map (eqToHom hright) := by
        simp
      _ = (γ⁻¹ ≫ eqToHom (congrArg p.obj hright).symm) ≫ p.map (eqToHom hright) := by
        exact congrArg (fun k ↦ k ≫ p.map (eqToHom hright)) hmap
      _ = γ⁻¹ ≫ (eqToHom (congrArg p.obj hright).symm ≫ p.map (eqToHom hright)) := by
        simp [Category.assoc]
      _ = γ⁻¹ := by
        rw [hcancel]
        simp
  have hmem_inv : γ⁻¹ ∈ (Functor.mapVertexGroup p e).range := by
    refine ⟨u.hom ≫ eqToHom hright, hloop⟩
  simpa using Subgroup.inv_mem (Functor.mapVertexGroup p e).range hmem_inv

/-- The stabilizer of the canonical point `⟨e, rfl⟩` for the fiber translation action is the
image of the vertex group at `e` under the covering functor. -/
-- Proof sketch: a loop `γ` at `p.obj e` fixes `⟨e, rfl⟩` exactly when its chosen lift starting at
-- `e` ends again at `e`; this is equivalent to `γ` lying in the range of `Functor.mapVertexGroup
-- p e`.
theorem fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range
    (hp : Functor.IsCovering p) (e : E) :
    @MulAction.stabilizer (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
      (fiberTranslationMulAction hp (p.obj e)) ⟨e, rfl⟩ =
      (Functor.mapVertexGroup p e).range := by
  let x₀ : p.Fiber (p.obj e) := ⟨e, rfl⟩
  ext γ
  constructor
  · intro hγ
    change fiberTranslationMap hp γ⁻¹ x₀ = x₀ at hγ
    -- A stabilizing loop is exactly a loop whose chosen lift closes up at `e`.
    exact mapVertexGroup_mem_of_fiberTranslation_inv_basepoint_fixed hp e hγ
  · rintro ⟨δ, rfl⟩
    change fiberTranslationMap hp (p.map δ)⁻¹ x₀ = x₀
    -- The inverse loop `δ⁻¹` upstairs lifts the base loop and returns to the basepoint.
    simpa [x₀] using
      (fiberTranslationMap_map_eq_of_hom (hp := hp) (x := e) (y := e) δ⁻¹)

/-- The stabilizer of a point `e` under fiber translation is the image of the vertex group
at `e.1`, transported along `e.2` to the vertex group at the base object. -/
theorem fiberTranslation_stabilizer_eq_mapVertexGroup_range
    (hp : Functor.IsCovering p) {b : B} (e : p.Fiber b) :
    @MulAction.stabilizer (b ⟶ b) (p.Fiber b) _ (fiberTranslationMulAction hp b) e =
      e.2 ▸ (Functor.mapVertexGroup p e.1).range := by
  rcases e with ⟨e, rfl⟩
  exact fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e

/-- If the fiber-translation action over `p.obj e` is pretransitive, a covering functor
`p` is universal at `e` if and only if that action is free. -/
theorem isUniversalCovering_iff_fiberTranslation_free
    (hp : Functor.IsCovering p) (e : E)
    (hpre : fiberTranslationMulAction.IsPretransitive hp (p.obj e)) :
    Functor.IsUniversalCovering p e ↔ fiberTranslationMulAction.IsFree hp (p.obj e) := by
  -- With the covering hypothesis fixed, universality means triviality of the vertex-group image.
  have hrange : Functor.IsUniversalCovering p e ↔ (Functor.mapVertexGroup p e).range = ⊥ :=
    ⟨Functor.IsUniversalCovering.mapVertexGroup_range_eq_bot, fun h ↦ ⟨hp, h⟩⟩
  -- Pretransitivity reduces freeness to triviality of the stabilizer at the distinguished point.
  have hfree := @MulAction.isCancelSMul_iff_stabilizer_eq_bot_of_isPretransitive
    (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
    (fiberTranslationMulAction hp (p.obj e)) hpre ⟨e, rfl⟩
  rw [fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e] at hfree
  exact hrange.trans hfree.symm

/-- A covering functor `p` is regular at `e` if and only if the stabilizer of `⟨e, rfl⟩`
under the fiber translation action over `p.obj e` is normal in the vertex group. -/
theorem isRegularCovering_iff_fiberTranslation_stabilizer_normal
    (hp : Functor.IsCovering p) (e : E) :
    Functor.IsRegularCovering p e ↔
      (@MulAction.stabilizer (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
        (fiberTranslationMulAction hp (p.obj e)) ⟨e, rfl⟩).Normal := by
  rw [fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e]
  exact ⟨Functor.IsRegularCovering.normal_mapVertexGroup_range, fun h ↦ ⟨hp, h⟩⟩

/-- If the total groupoid is connected, a covering functor `p` is universal at `e` if and only
if the fiber translation action over `p.obj e` is free and transitive. -/
theorem isUniversalCovering_iff_fiberTranslation_free_and_transitive [IsConnected E]
    (hp : Functor.IsCovering p) (e : E) :
    Functor.IsUniversalCovering p e ↔
      fiberTranslationMulAction.IsFree hp (p.obj e) ∧
        fiberTranslationMulAction.IsTransitive hp (p.obj e) := by
  -- Connectedness supplies pretransitivity for the freeness criterion.
  have hfree :
      Functor.IsUniversalCovering p e ↔ fiberTranslationMulAction.IsFree hp (p.obj e) :=
    isUniversalCovering_iff_fiberTranslation_free hp e
      (fiberTranslationMulAction_isPretransitive hp (p.obj e))
  rw [hfree]
  exact ⟨fun h ↦ ⟨h, fiberTranslationMulAction_isTransitive hp (p.obj e)⟩, And.left⟩

/-- For a covering functor `p` with connected total groupoid, regularity at `e` is equivalent
to normality of the basepoint stabilizer, and universality at `e` is equivalent to freeness
and transitivity of the same fiber translation action over `p.obj e`. -/
theorem regular_and_universal_covering_characterizations
    (hp : Functor.IsCovering p) (e : E) [IsConnected E] :
    (Functor.IsRegularCovering p e ↔
        (@MulAction.stabilizer (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
          (fiberTranslationMulAction hp (p.obj e)) ⟨e, rfl⟩).Normal) ∧
      (Functor.IsUniversalCovering p e ↔
        fiberTranslationMulAction.IsFree hp (p.obj e) ∧
          fiberTranslationMulAction.IsTransitive hp (p.obj e)) :=
  ⟨isRegularCovering_iff_fiberTranslation_stabilizer_normal hp e,
    isUniversalCovering_iff_fiberTranslation_free_and_transitive hp e⟩

/-- The image under a covering functor of the vertex group at `e.1`, transported along `e.2`,
is the stabilizer of the fiber point `e` under the fiber translation action. -/
theorem mapVertexGroup_range_eq_fiberTranslation_stabilizer
    (hp : Functor.IsCovering p) {b : B} (e : p.Fiber b) :
    e.2 ▸ (Functor.mapVertexGroup p e.1).range =
      @MulAction.stabilizer (b ⟶ b) (p.Fiber b) _ (fiberTranslationMulAction hp b) e :=
  (fiberTranslation_stabilizer_eq_mapVertexGroup_range hp e).symm

/-- For a covering functor `p` and a point `e` in the fiber over `b`, the conjugate by a loop `g`
of the transported vertex-group image at `e` is the transported image at a point of the same
fiber. Applying `g` in the fiber translation action translates `e` along the inverse of `g`. -/
theorem exists_fiberPoint_mapVertexGroup_range_eq_conjugate (hp : Functor.IsCovering p) {b : B}
    (e : p.Fiber b) (g : b ⟶ b) :
    ∃ e' : p.Fiber b,
      e'.2 ▸ (Functor.mapVertexGroup p e'.1).range =
        MulAut.conj g • (e.2 ▸ (Functor.mapVertexGroup p e.1).range) := by
  let e' := (fiberTranslationMulAction hp b).smul g e
  refine ⟨e', ?_⟩
  calc
    e'.2 ▸ (Functor.mapVertexGroup p e'.1).range =
        @MulAction.stabilizer (b ⟶ b) (p.Fiber b) _ (fiberTranslationMulAction hp b) e' :=
      mapVertexGroup_range_eq_fiberTranslation_stabilizer hp e'
    _ = (@MulAction.stabilizer (b ⟶ b) (p.Fiber b) _ (fiberTranslationMulAction hp b) e).map
          (MulAut.conj g).toMonoidHom :=
      @MulAction.stabilizer_smul_eq_stabilizer_map_conj (b ⟶ b) (p.Fiber b) _
        (fiberTranslationMulAction hp b) g e
    _ = MulAut.conj g • (e.2 ▸ (Functor.mapVertexGroup p e.1).range) := by
      rw [mapVertexGroup_range_eq_fiberTranslation_stabilizer hp e, Subgroup.pointwise_smul_def]
      rfl

/-- Fiber translation along the equality morphism of `h` transports any point of the
source fiber along `h`. -/
lemma fiberTranslationMap_apply_eqToHom (hp : Functor.IsCovering p) {b b' : B}
    (h : b = b') (x : p.Fiber b) :
    fiberTranslationMap hp (eqToHom h) x = h ▸ x := by
  cases h
  exact congrFun (fiberTranslationMap_id hp b) x

/-- Translating the fiber point `⟨e, h⟩` along `γ` agrees with translating the canonical
point `⟨e, rfl⟩` after precomposing `γ` with the equality morphism of `h`. -/
lemma fiberTranslationMap_mk_eq_comp_eqToHom (hp : Functor.IsCovering p)
    {e : E} {b b' : B} (h : p.obj e = b) (γ : b ⟶ b') :
    fiberTranslationMap hp γ ⟨e, h⟩ =
      fiberTranslationMap hp (eqToHom h ≫ γ) ⟨e, rfl⟩ := by
  cases h
  simp

/-- A loop at `p.obj e` lies in the image of the vertex group at `e` exactly when
translation along the loop fixes the canonical fiber point `⟨e, rfl⟩`. -/
private theorem mem_mapVertexGroup_range_iff_fiberTranslationMap_basepoint_eq
    (hp : Functor.IsCovering p) (e : E) (γ : p.obj e ⟶ p.obj e) :
    γ ∈ (Functor.mapVertexGroup p e).range ↔
      fiberTranslationMap hp γ ⟨e, rfl⟩ = ⟨e, rfl⟩ := by
  constructor
  · rintro ⟨δ, rfl⟩
    exact fiberTranslationMap_map_eq_of_hom hp δ
  · intro hγ
    have hstab : γ⁻¹ ∈ @MulAction.stabilizer (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
        (fiberTranslationMulAction hp (p.obj e)) ⟨e, rfl⟩ := by
      change fiberTranslationMap hp (γ⁻¹)⁻¹ ⟨e, rfl⟩ = ⟨e, rfl⟩
      rw [inv_inv]
      exact hγ
    rw [fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e] at hstab
    simpa using Subgroup.inv_mem (Functor.mapVertexGroup p e).range hstab

/-- A loop in the transported image of the vertex group at `e` fixes the fiber point
`⟨e, h⟩` under fiber translation along that loop. -/
lemma fiberTranslationMap_eq_self_of_mem_mapVertexGroup_range (hp : Functor.IsCovering p)
    {e : E} {b : B} (h : p.obj e = b) (δ : b ⟶ b)
    (hδ : δ ∈ h ▸ (Functor.mapVertexGroup p e).range) :
    fiberTranslationMap hp δ ⟨e, h⟩ = ⟨e, h⟩ := by
  cases h
  exact (mem_mapVertexGroup_range_iff_fiberTranslationMap_basepoint_eq hp e δ).mp hδ

universe u₃ v₃

/-- Suppose the image under `f` of the vertex group at `x₀` is contained in the image
under the covering functor `p` of the vertex group at `e₀.1`, transported along `e₀.2`.
Then translating `e₀` along the image of an arrow from `x₀` to `x` gives the same
endpoint for every choice of that arrow. -/
theorem fiberTranslationMap_eq_of_range_le
    {X : Type u₃} {E : Type u₁} {B : Type u₂}
    [Groupoid.{v₃} X] [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    {p : E ⥤ B} (hp : Functor.IsCovering p) {f : X ⥤ B} (x₀ : X) (e₀ : p.Fiber (f.obj x₀))
    (hsub : (Functor.mapVertexGroup f x₀).range ≤
      e₀.2 ▸ (Functor.mapVertexGroup p e₀.1).range)
    {x : X} (α₁ α₂ : x₀ ⟶ x) :
    fiberTranslationMap hp (f.map α₁) e₀ = fiberTranslationMap hp (f.map α₂) e₀ := by
  symm
  -- Compare the two candidate lifts by the loop based at `x₀` obtained from `α₂` and `α₁`.
  have hloop :
      f.map (α₂ ≫ CategoryTheory.Groupoid.inv α₁) ∈
        e₀.2 ▸ (Functor.mapVertexGroup p e₀.1).range := by
    apply hsub
    refine ⟨α₂ ≫ CategoryTheory.Groupoid.inv α₁, ?_⟩
    simp [Functor.map_comp]
  -- The subgroup condition forces that comparison loop to fix the chosen basepoint in the fiber.
  have hfix :
      fiberTranslationMap hp (f.map (α₂ ≫ CategoryTheory.Groupoid.inv α₁)) e₀ = e₀ := by
    exact fiberTranslationMap_eq_self_of_mem_mapVertexGroup_range hp e₀.2
      (f.map (α₂ ≫ CategoryTheory.Groupoid.inv α₁)) hloop
  -- Rewrite the lift along `α₂` as the comparison loop followed by the lift along `α₁`.
  calc
    fiberTranslationMap hp (f.map α₂) e₀ =
        fiberTranslationMap hp (f.map ((α₂ ≫ CategoryTheory.Groupoid.inv α₁) ≫ α₁)) e₀ := by
      simp
    _ = fiberTranslationMap hp (f.map α₁)
          (fiberTranslationMap hp (f.map (α₂ ≫ CategoryTheory.Groupoid.inv α₁)) e₀) := by
      simpa [Functor.map_comp] using
        congrArg (fun m => m e₀)
          (fiberTranslationMap_comp hp
            (f.map (α₂ ≫ CategoryTheory.Groupoid.inv α₁)) (f.map α₁))
    _ = fiberTranslationMap hp (f.map α₁) e₀ := by
      rw [hfix]

private theorem mem_mapEnd_range_iff_asHom_mem_mapVertexGroup_range
    (e : E) (γ : End (p.obj e)) :
    γ ∈ (Functor.mapEnd e p).range ↔ γ.asHom ∈ (Functor.mapVertexGroup p e).range := by
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨δ.asHom, congrArg End.asHom hδ⟩
  · rintro ⟨δ, hδ⟩
    exact ⟨End.of δ, End.ext hδ⟩

/-- The stabilizer of the distinguished point for direct translation by `End (p.obj e)`
is the image of the endomorphism group of `e` under the covering functor. -/
theorem vertexGroupMulAction_basepoint_stabilizer_eq_mapVertexGroup_range
    (hp : Functor.IsCovering p) (e : E) :
    @MulAction.stabilizer (End (p.obj e)) (p.Fiber (p.obj e)) _
      (Functor.vertexGroupMulAction (fiberTranslationFunctor hp) (p.obj e)) ⟨e, rfl⟩ =
      (Functor.mapEnd e p).range := by
  ext γ
  change fiberTranslationMap hp γ.asHom ⟨e, rfl⟩ = ⟨e, rfl⟩ ↔
    γ ∈ (Functor.mapEnd e p).range
  exact (mem_mapVertexGroup_range_iff_fiberTranslationMap_basepoint_eq hp e γ.asHom).symm.trans
    (mem_mapEnd_range_iff_asHom_mem_mapVertexGroup_range e γ).symm

/-- Left cosets of the image in the reversed endomorphism group correspond to right cosets
of the image in the vertex group. -/
private theorem leftRel_mapEnd_range_iff_rightRel_mapVertexGroup_range
    (e : E) (γ₁ γ₂ : p.obj e ⟶ p.obj e) :
    QuotientGroup.leftRel (Functor.mapEnd e p).range (End.of γ₁) (End.of γ₂) ↔
      QuotientGroup.rightRel (Functor.mapVertexGroup p e).range γ₁ γ₂ := by
  rw [QuotientGroup.leftRel_apply, QuotientGroup.rightRel_apply]
  exact mem_mapEnd_range_iff_asHom_mem_mapVertexGroup_range e
    ((End.of γ₁)⁻¹ * End.of γ₂)

/-- Loops in the same right coset of the image of the vertex group at `e` determine the same
endpoint by direct translation from the distinguished point of the fiber over `p.obj e`. -/
theorem fiberTranslation_basepoint_eq_of_mem_mapVertexGroup_range (hp : Functor.IsCovering p)
    (e : E) (γ₁ γ₂ : p.obj e ⟶ p.obj e)
    (hγ : γ₂ * γ₁⁻¹ ∈ (Functor.mapVertexGroup p e).range) :
    fiberTranslationMap hp γ₁ ⟨e, rfl⟩ = fiberTranslationMap hp γ₂ ⟨e, rfl⟩ := by
  let x₀ : p.Fiber (p.obj e) := ⟨e, rfl⟩
  let action := Functor.vertexGroupMulAction (fiberTranslationFunctor hp) (p.obj e)
  have hrel := (leftRel_mapEnd_range_iff_rightRel_mapVertexGroup_range e γ₁ γ₂).mpr
    (QuotientGroup.rightRel_apply.mpr hγ)
  rw [← vertexGroupMulAction_basepoint_stabilizer_eq_mapVertexGroup_range hp e] at hrel
  have hcoset :
      (QuotientGroup.mk (End.of γ₁) :
        End (p.obj e) ⧸ @MulAction.stabilizer (End (p.obj e)) (p.Fiber (p.obj e)) _ action x₀) =
      QuotientGroup.mk (End.of γ₂) :=
    _root_.Quotient.sound hrel
  have hendpoint := congrArg (@MulAction.ofQuotientStabilizer (End (p.obj e))
    (p.Fiber (p.obj e)) _ action x₀) hcoset
  exact hendpoint

/-- The canonical map from the left cosets of the image of the vertex group at `e` to the
fiber over `p.obj e`, obtained by identifying the image with the stabilizer of the basepoint. -/
noncomputable def quotientMapVertexGroupRangeToFiber (hp : Functor.IsCovering p) (e : E) :
    (p.obj e ⟶ p.obj e) ⧸ (Functor.mapVertexGroup p e).range → p.Fiber (p.obj e) :=
  @MulAction.ofQuotientStabilizer (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
      (fiberTranslationMulAction hp (p.obj e)) ⟨e, rfl⟩ ∘
    Subgroup.quotientEquivOfEq
      (fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e).symm

/-- On a left coset representative, the quotient-to-fiber map translates the distinguished
basepoint along the inverse loop. -/
@[simp] theorem quotientMapVertexGroupRangeToFiber_mk (hp : Functor.IsCovering p) (e : E)
    (γ : p.obj e ⟶ p.obj e) :
    quotientMapVertexGroupRangeToFiber hp e (QuotientGroup.mk γ) =
      fiberTranslationMap hp γ⁻¹ ⟨e, rfl⟩ := by
  rw [quotientMapVertexGroupRangeToFiber, Function.comp_apply, Subgroup.quotientEquivOfEq_mk]
  exact @MulAction.ofQuotientStabilizer_mk (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
    (fiberTranslationMulAction hp (p.obj e)) ⟨e, rfl⟩ γ

/-- If the fiber-translation action over `p.obj e` is pretransitive, the canonical map from
`π(B, p.obj e) / p(π(E, e))` to that fiber is bijective. -/
theorem quotientMapVertexGroupRangeToFiber_bijectiveOfIsPretransitive
    (hp : Functor.IsCovering p) (e : E)
    (htrans : fiberTranslationMulAction.IsPretransitive hp (p.obj e)) :
    Function.Bijective (quotientMapVertexGroupRangeToFiber hp e) :=
  (@ofQuotientStabilizer_bijective_of_isPretransitive (p.obj e ⟶ p.obj e)
    (p.Fiber (p.obj e)) _ (fiberTranslationMulAction hp (p.obj e)) htrans ⟨e, rfl⟩).comp
    (Subgroup.quotientEquivOfEq
      (fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e).symm).bijective

/-- Pretransitivity of fiber translation over `p.obj e` makes the canonical quotient-to-fiber
map an equivalence. -/
noncomputable def quotientMapVertexGroupRangeToFiberEquivOfIsPretransitive
    (hp : Functor.IsCovering p) (e : E)
    (htrans : fiberTranslationMulAction.IsPretransitive hp (p.obj e)) :
    (p.obj e ⟶ p.obj e) ⧸ (Functor.mapVertexGroup p e).range ≃ p.Fiber (p.obj e) :=
  Equiv.ofBijective
    (quotientMapVertexGroupRangeToFiber hp e)
    (quotientMapVertexGroupRangeToFiber_bijectiveOfIsPretransitive hp e htrans)

/-- The forward map of the equivalence on a left coset is the canonical quotient-to-fiber map. -/
@[simp] theorem quotientMapVertexGroupRangeToFiberEquivOfIsPretransitive_apply
    (hp : Functor.IsCovering p) (e : E)
    (htrans : fiberTranslationMulAction.IsPretransitive hp (p.obj e))
    (q : (p.obj e ⟶ p.obj e) ⧸ (Functor.mapVertexGroup p e).range) :
    quotientMapVertexGroupRangeToFiberEquivOfIsPretransitive hp e htrans q =
      quotientMapVertexGroupRangeToFiber hp e q := rfl

/-- For a universal covering with pretransitive fiber translation, directly lifting loops
from `e` gives a bijection from the vertex group at `p.obj e` to the fiber over `p.obj e`. -/
theorem vertexGroupToFiber_bijectiveOfIsUniversalCovering (hp : Functor.IsUniversalCovering p e)
    (htrans : fiberTranslationMulAction.IsPretransitive hp.isCovering (p.obj e)) :
    Function.Bijective
      (fun γ : p.obj e ⟶ p.obj e ↦
        fiberTranslationMap hp.isCovering γ ⟨e, rfl⟩) := by
  let quotientToFiber :
      (p.obj e ⟶ p.obj e) ⧸ (⊥ : Subgroup (p.obj e ⟶ p.obj e)) → p.Fiber (p.obj e) :=
    quotientMapVertexGroupRangeToFiber hp.isCovering e ∘
      Subgroup.quotientEquivOfEq hp.mapVertexGroup_range_eq_bot.symm
  have hquotientToFiber : Function.Bijective quotientToFiber :=
    (quotientMapVertexGroupRangeToFiber_bijectiveOfIsPretransitive hp.isCovering e htrans).comp
      (Subgroup.quotientEquivOfEq hp.mapVertexGroup_range_eq_bot.symm).bijective
  let inverseLift : (p.obj e ⟶ p.obj e) → p.Fiber (p.obj e) :=
    quotientToFiber ∘ QuotientGroup.quotientBot.symm
  have hinverseLift : Function.Bijective inverseLift :=
    hquotientToFiber.comp QuotientGroup.quotientBot.symm.bijective
  have hinverseLift_apply (γ : p.obj e ⟶ p.obj e) :
      inverseLift γ = fiberTranslationMap hp.isCovering γ⁻¹ ⟨e, rfl⟩ := by
    change quotientMapVertexGroupRangeToFiber hp.isCovering e
        (Subgroup.quotientEquivOfEq hp.mapVertexGroup_range_eq_bot.symm
          (QuotientGroup.quotientBot.symm γ)) = _
    rw [QuotientGroup.quotientBot_symm_apply, Subgroup.quotientEquivOfEq_mk,
      quotientMapVertexGroupRangeToFiber_mk]
  -- Precomposing inverse-loop lifting with inversion recovers direct lifting.
  let invert := Equiv.inv (p.obj e ⟶ p.obj e)
  have hdirect : inverseLift ∘ invert =
      (fun γ : p.obj e ⟶ p.obj e ↦ fiberTranslationMap hp.isCovering γ ⟨e, rfl⟩) := by
    funext γ
    change inverseLift γ⁻¹ = _
    rw [hinverseLift_apply, inv_inv]
  rw [← hdirect]
  exact hinverseLift.comp invert.bijective

/-- For a universal covering with pretransitive fiber translation, direct lifting from `e`
gives an equivalence of types between the vertex group at `p.obj e` and the fiber over it. -/
noncomputable def vertexGroupToFiberEquivOfIsUniversalCovering
    (hp : Functor.IsUniversalCovering p e)
    (htrans : fiberTranslationMulAction.IsPretransitive hp.isCovering (p.obj e)) :
    (p.obj e ⟶ p.obj e) ≃ p.Fiber (p.obj e) :=
  Equiv.ofBijective
    (fun γ : p.obj e ⟶ p.obj e ↦ fiberTranslationMap hp.isCovering γ ⟨e, rfl⟩)
    (vertexGroupToFiber_bijectiveOfIsUniversalCovering hp htrans)

/-- The universal-covering equivalence sends a loop to the endpoint of its lift starting at
the distinguished point `⟨e, rfl⟩`. -/
@[simp] theorem vertexGroupToFiberEquivOfIsUniversalCovering_apply
    (hp : Functor.IsUniversalCovering p e)
    (htrans : fiberTranslationMulAction.IsPretransitive hp.isCovering (p.obj e))
    (γ : p.obj e ⟶ p.obj e) :
    vertexGroupToFiberEquivOfIsUniversalCovering hp htrans γ =
      fiberTranslationMap hp.isCovering γ ⟨e, rfl⟩ := rfl

end CategoryTheory.Functor.IsCovering
