/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.FiberTranslation
import ReasLib.CategoryTheory.Functor.VertexGroup

/-!
# Lifting functors through groupoid coverings

A functor from a connected groupoid admits a unique lift through a covering with a
prescribed lift of its base object exactly when the image of the source vertex group
is contained in the covering's vertex-group image at the prescribed point. Both
images are compared in the vertex group of the same base object.

The subgroup condition makes the endpoint of a lifted arrow from the base object
independent of the chosen arrow. Unique lifting in each outgoing star then defines
the lift on morphisms.
-/

/- Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
-/

universe u₁ u₂ u₃ v₁ v₂ v₃

open CategoryTheory

namespace CategoryTheory.Functor.IsCovering

variable {X : Type u₁} {E : Type u₂} {B : Type u₃}
variable [Groupoid.{v₁} X] [Groupoid.{v₂} E] [Groupoid.{v₃} B]

/-- Given a family of arrows `a x : x₀ ⟶ x`, the chosen point over `f.obj x` is the endpoint
of the lift of `f.map (a x)` starting at `e₀`. -/
private noncomputable def chosenLiftObj {p : E ⥤ B} (hp : Functor.IsCovering p) {f : X ⥤ B}
    {x₀ : X} (e₀ : p.Fiber (f.obj x₀)) (a : ∀ x : X, x₀ ⟶ x) (x : X) : p.Fiber (f.obj x) :=
  fiberTranslationMap hp (f.map (a x)) e₀

/-- If the vertex-group image of `f` at `x₀` lies in the transported vertex-group image of
`p` at `e₀.1`, then translation along `f.map β` takes the chosen lift of `x` to the
chosen lift of `y` for every arrow `β : x ⟶ y`. -/
private lemma fiberTranslationMap_chosenLiftObj {p : E ⥤ B} (hp : Functor.IsCovering p)
    {f : X ⥤ B} (x₀ : X) (e₀ : p.Fiber (f.obj x₀))
    (hsub : (Functor.mapVertexGroup f x₀).range ≤
      e₀.2 ▸ (Functor.mapVertexGroup p e₀.1).range)
    (a : ∀ x : X, x₀ ⟶ x) {x y : X} (β : x ⟶ y) :
    fiberTranslationMap hp (f.map β) (chosenLiftObj hp e₀ a x) =
      chosenLiftObj hp e₀ a y := by
  -- Concatenate the chosen arrow to x with β, then apply path independence.
  calc
    fiberTranslationMap hp (f.map β) (chosenLiftObj hp e₀ a x) =
        fiberTranslationMap hp (f.map (a x ≫ β)) e₀ := by
      rw [chosenLiftObj, Functor.map_comp]
      exact (congrFun (fiberTranslationMap_comp hp (f.map (a x)) (f.map β)) e₀).symm
    _ = chosenLiftObj hp e₀ a y :=
      fiberTranslationMap_eq_of_range_le hp x₀ e₀ hsub (a x ≫ β) (a y)

variable [CategoryTheory.IsConnected X]

/-- For a covering functor `p : E ⥤ B`, a functor `f : X ⥤ B` from a connected groupoid,
and a fiber point `e₀` over `f.obj x₀`, there is a unique lift `g : X ⥤ E` with
`g ⋙ p = f` and `g.obj x₀ = e₀.1` exactly when the vertex-group image of `f` at `x₀`
is contained in the image of the vertex group at `e₀.1` under `p`, transported along `e₀.2`.

The subgroup inclusion makes the endpoint of the lift of `f.map α` from `e₀` independent
of the arrow `α : x₀ ⟶ x`. Star lifting then determines the action on morphisms. -/
public theorem existsUnique_lift_iff_mapVertexGroup_range_le {p : E ⥤ B} (hp : Functor.IsCovering p)
    {f : X ⥤ B} (x₀ : X) (e₀ : p.Fiber (f.obj x₀)) :
    (∃! g : X ⥤ E, g ⋙ p = f ∧ g.obj x₀ = e₀.1) ↔
      (Functor.mapVertexGroup f x₀).range ≤
        e₀.2 ▸ (Functor.mapVertexGroup p e₀.1).range := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact Functor.mapVertexGroup_range_le_of_lift x₀ e₀ hg.1 hg.2
  · intro hsub
    classical
    -- Compare parallel arrows by the loop obtained by composing one with the inverse of the other.
    have homInjective (e e' : E) : Function.Injective (p.map : (e ⟶ e') → _) := by
      intro u v huv
      have hloop : u ≫ CategoryTheory.inv v = 𝟙 e := by
        apply hp.mapVertexGroup_injective e
        change p.map (u ≫ CategoryTheory.inv v) = p.map (𝟙 e)
        simp [Functor.map_comp, huv]
      simpa [Category.assoc] using congrArg (fun k : e ⟶ e ↦ k ≫ v) hloop
    -- Connectedness supplies an arrow from x₀ to each object.
    let a : ∀ x : X, x₀ ⟶ x := fun x ↦
      Classical.choice (CategoryTheory.nonempty_hom_of_preconnected_groupoid x₀ x)
    let gObj : ∀ x : X, p.Fiber (f.obj x) := chosenLiftObj hp e₀ a
    have hgObj_comp {x y : X} (β : x ⟶ y) :
        fiberTranslationMap hp (f.map β) (gObj x) = gObj y :=
      fiberTranslationMap_chosenLiftObj hp x₀ e₀ hsub a β
    have hgObj₀ : gObj x₀ = e₀ := by
      -- Path independence lets us use the identity arrow at the basepoint.
      have hid : fiberTranslationMap hp (f.map (𝟙 x₀)) e₀ = e₀ := by
        rw [f.map_id]
        exact congrFun (fiberTranslationMap_id hp (f.obj x₀)) e₀
      exact (fiberTranslationMap_eq_of_range_le hp x₀ e₀ hsub (a x₀) (𝟙 x₀)).trans hid
    have hgObj_val_comp {x y : X} (β : x ⟶ y) :
        (starLift hp (f.map β) (gObj x)).right = (gObj y).1 :=
      congrArg Subtype.val (hgObj_comp β)
    let gMap : ∀ {x y : X}, (x ⟶ y) → ((gObj x).1 ⟶ (gObj y).1) := fun β ↦
      (starLift hp (f.map β) (gObj _)).hom ≫ eqToHom (hgObj_val_comp β)
    have hgMap_transport {x y : X} (β : x ⟶ y) :
        eqToHom (starLift_obj hp (f.map β) (gObj x)).symm ≫ p.map (eqToHom (hgObj_val_comp β)) =
          eqToHom (gObj y).2.symm := by
      -- The composite endpoint equality and the fiber witness agree by proof irrelevance.
      rw [eqToHom_map, eqToHom_trans]
    have hgMap_over {x y : X} (β : x ⟶ y) :
        p.map (gMap β) =
          eqToHom (gObj x).2 ≫ f.map β ≫ eqToHom (gObj y).2.symm := by
      dsimp only [gMap]
      rw [p.map_comp, starLift_hom_over, Category.assoc, Category.assoc, hgMap_transport]
    have hgMap_id (x : X) : gMap (𝟙 x) = 𝟙 (gObj x).1 := by
      apply homInjective
      rw [hgMap_over]
      simp
    have hgMap_comp {x y z : X} (β : x ⟶ y) (γ : y ⟶ z) :
        gMap (β ≫ γ) = gMap β ≫ gMap γ := by
      apply homInjective
      calc
        p.map (gMap (β ≫ γ)) =
            eqToHom (gObj x).2 ≫ f.map (β ≫ γ) ≫ eqToHom (gObj z).2.symm :=
          hgMap_over (β ≫ γ)
        _ = (eqToHom (gObj x).2 ≫ f.map β ≫ eqToHom (gObj y).2.symm) ≫
            (eqToHom (gObj y).2 ≫ f.map γ ≫ eqToHom (gObj z).2.symm) := by
          simp [Functor.map_comp, Category.assoc]
        _ = p.map (gMap β) ≫ p.map (gMap γ) := by
          rw [hgMap_over β, hgMap_over γ]
        _ = p.map (gMap β ≫ gMap γ) := (p.map_comp (gMap β) (gMap γ)).symm
    let g : X ⥤ E := {
      obj := fun x ↦ (gObj x).1
      map := fun β ↦ gMap β
      map_id := hgMap_id
      map_comp := fun β γ ↦ hgMap_comp β γ
    }
    have hg : g ⋙ p = f := by
      refine Functor.ext (fun x ↦ (gObj x).2) ?_
      intro x y β
      exact hgMap_over β
    have hg₀ : g.obj x₀ = e₀.1 :=
      congrArg Subtype.val hgObj₀
    refine ⟨g, ⟨hg, hg₀⟩, ?_⟩
    intro g' hg'
    let e₀' : p.Fiber (f.obj x₀) := ⟨g'.obj x₀, Functor.congr_obj hg'.1 x₀⟩
    have he₀' : e₀' = e₀ := Subtype.ext hg'.2
    have hpath (x : X) : Under.mk (g'.map (a x)) = starLift hp (f.map (a x)) e₀' := by
      -- Compare the lifts in the star of g'.obj x₀ before identifying the basepoints.
      apply (hp.star_bijective (g'.obj x₀)).injective
      calc
        (Under.post p).obj (Under.mk (g'.map (a x))) =
            Under.mk (p.map (g'.map (a x))) := rfl
        _ = Under.mk (eqToHom e₀'.2 ≫ f.map (a x) ≫ eqToHom (Functor.congr_obj hg'.1 x).symm) :=
          congrArg Under.mk (Functor.congr_hom hg'.1 (a x))
        _ = Under.mk (eqToHom e₀'.2 ≫ f.map (a x)) := by
          simpa only [Category.assoc] using
            under_mk_comp_eqToHom (eqToHom e₀'.2 ≫ f.map (a x)) (Functor.congr_obj hg'.1 x).symm
        _ = (Under.post p).obj (starLift hp (f.map (a x)) e₀') := by
          rw [starLift_post_eq, fiber_transport_under_mk]
    have hobj (x : X) : g'.obj x = g.obj x := by
      have hright : g'.obj x = (starLift hp (f.map (a x)) e₀').right :=
        congrArg Under.right (hpath x)
      exact hright.trans (congrArg (fun e ↦ (starLift hp (f.map (a x)) e).right) he₀')
    -- The projection determines each lifted arrow once its endpoints are identified.
    refine Functor.ext hobj ?_
    intro x y β
    apply homInjective
    have hcomp : g' ⋙ p = g ⋙ p := hg'.1.trans hg.symm
    have hmap := Functor.congr_hom hcomp β
    change p.map (g'.map β) =
      eqToHom (congrArg p.obj (hobj x)) ≫ p.map (g.map β) ≫
        eqToHom (congrArg p.obj (hobj y).symm) at hmap
    rw [p.map_comp, p.map_comp, eqToHom_map, eqToHom_map]
    exact hmap

end CategoryTheory.Functor.IsCovering
