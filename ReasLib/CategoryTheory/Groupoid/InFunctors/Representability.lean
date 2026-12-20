/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Representability of groupoids in functors

Coyoneda presentations with an existing pushout and the isomorphism-invariant
representability property of a groupoid in functors.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

/-- The evaluated pullback projections give a compatible pair of morphisms out of `R`. -/
private theorem pullbackCoyonedaHomApp_condition {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C)
    (x : (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T) :
    src ≫
        pullback.fst ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x) =
      tgt ≫
        pullback.snd ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x) := by
  change (coyoneda.map (op src)).app T
      (pullback.fst ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
        ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x)) =
    (coyoneda.map (op tgt)).app T
      (pullback.snd ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
        ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x))
  have h := congrArg (fun k => k x)
    (congrArg (fun k => k.app T)
      (pullback.condition (f := coyoneda.map (op src)) (g := coyoneda.map (op tgt))))
  have hfstIso :
      pullback.fst ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x) =
        (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x := by
    simpa only [NatTrans.comp_app, CategoryTheory.comp_apply] using
      congrArg (fun k => k x)
        (pullbackObjIso_hom_comp_fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)
  have hsndIso :
      pullback.snd ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x) =
        (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x := by
    simpa only [NatTrans.comp_app, CategoryTheory.comp_apply] using
      congrArg (fun k => k x)
        (pullbackObjIso_hom_comp_snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)
  simpa only [hfstIso, hsndIso, NatTrans.comp_app, CategoryTheory.comp_apply] using h

/-- The `T`-component of the coyoneda comparison out of the functor-level pullback. -/
def pullbackCoyonedaHomApp {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (T : C) :
    (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T ⟶
      (coyoneda.obj (op (pushout src tgt))).obj T :=
  ↾fun x ↦
    pushout.desc
      (pullback.fst ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
        ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x))
      (pullback.snd ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
        ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x))
      (by exact pullbackCoyonedaHomApp_condition src tgt T x)

/-- Precomposition with the pushout inclusions gives a compatible pair of arrows. -/
private theorem pullbackCoyonedaInvApp_condition {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C) (h : pushout src tgt ⟶ T) :
    (coyoneda.map (op src)).app T (pushout.inl src tgt ≫ h) =
      (coyoneda.map (op tgt)).app T (pushout.inr src tgt ≫ h) := by
  change src ≫ pushout.inl src tgt ≫ h = tgt ≫ pushout.inr src tgt ≫ h
  rw [← Category.assoc, ← Category.assoc, pushout.condition]

/-- The `T`-component of the coyoneda comparison into the functor-level pullback. -/
def pullbackCoyonedaInvApp {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (T : C) :
    (coyoneda.obj (op (pushout src tgt))).obj T ⟶
      (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T :=
  ↾fun h ↦
    (pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).inv
      ((Types.pullbackIsoPullback
          ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)).inv
        ⟨⟨pushout.inl src tgt ≫ h, pushout.inr src tgt ≫ h⟩,
          by exact pullbackCoyonedaInvApp_condition src tgt T h⟩)

/-- The forward comparison has the prescribed restriction along the left inclusion. -/
private theorem pullbackCoyonedaHomApp_inl {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C)
    (x : (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T) :
    pushout.inl src tgt ≫ pullbackCoyonedaHomApp src tgt T x =
      (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x := by
  change pushout.inl src tgt ≫ pushout.desc _ _ _ = _
  rw [pushout.inl_desc]
  exact congrArg (fun k => k x)
    (pullbackObjIso_hom_comp_fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)

/-- The forward comparison has the prescribed restriction along the right inclusion. -/
private theorem pullbackCoyonedaHomApp_inr {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C)
    (x : (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T) :
    pushout.inr src tgt ≫ pullbackCoyonedaHomApp src tgt T x =
      (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x := by
  change pushout.inr src tgt ≫ pushout.desc _ _ _ = _
  rw [pushout.inr_desc]
  exact congrArg (fun k => k x)
    (pullbackObjIso_hom_comp_snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)

/-- The reverse comparison recovers the left restriction under the first projection. -/
private theorem pullbackCoyonedaInvApp_fst {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C) (h : pushout src tgt ⟶ T) :
    (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T
        (pullbackCoyonedaInvApp src tgt T h) = pushout.inl src tgt ≫ h := by
  change (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T
      ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).inv
        ((Types.pullbackIsoPullback
          ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)).inv
          ⟨⟨pushout.inl src tgt ≫ h, pushout.inr src tgt ≫ h⟩, _⟩)) = _
  rw [← CategoryTheory.comp_apply, pullbackObjIso_inv_comp_fst]
  rw [← CategoryTheory.comp_apply, Types.pullbackIsoPullback_inv_fst]
  rfl

/-- The reverse comparison recovers the right restriction under the second projection. -/
private theorem pullbackCoyonedaInvApp_snd {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C) (h : pushout src tgt ⟶ T) :
    (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T
        (pullbackCoyonedaInvApp src tgt T h) = pushout.inr src tgt ≫ h := by
  change (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T
      ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).inv
        ((Types.pullbackIsoPullback
          ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)).inv
          ⟨⟨pushout.inl src tgt ≫ h, pushout.inr src tgt ≫ h⟩, _⟩)) = _
  rw [← CategoryTheory.comp_apply, pullbackObjIso_inv_comp_snd]
  rw [← CategoryTheory.comp_apply, Types.pullbackIsoPullback_inv_snd]
  rfl

/-- The forward coyoneda comparison commutes with transitions in the base category. -/
private theorem pullbackCoyonedaHomApp_naturality {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] {T T' : C} (f : T ⟶ T') :
    (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).map f ≫
        pullbackCoyonedaHomApp src tgt T' =
      pullbackCoyonedaHomApp src tgt T ≫ (coyoneda.obj (op (pushout src tgt))).map f := by
  ext x
  change pullbackCoyonedaHomApp src tgt T'
      ((pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).map f x) =
    pullbackCoyonedaHomApp src tgt T x ≫ f
  apply pushout.hom_ext
  · rw [← Category.assoc, pullbackCoyonedaHomApp_inl, pullbackCoyonedaHomApp_inl]
    exact (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).naturality_apply f x
  · rw [← Category.assoc, pullbackCoyonedaHomApp_inr, pullbackCoyonedaHomApp_inr]
    exact (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).naturality_apply f x

/-- The evaluated pullback projections jointly determine an element. -/
private theorem pullbackCoyoneda_point_ext {objU objR : C}
    (src tgt : objU ⟶ objR) (T : C)
    {x y : (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T}
    (hfst : (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x =
      (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T y)
    (hsnd : (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x =
      (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T y) : x = y := by
  apply (pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).toEquiv.injective
  apply PullbackCone.IsLimit.type_ext
    (pullbackIsPullback ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T))
  · calc
      _ = pullback.fst ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x) := by rfl
      _ = (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x := by
        simpa only [NatTrans.comp_app, CategoryTheory.comp_apply] using
          congrArg (fun k => k x)
            (pullbackObjIso_hom_comp_fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)
      _ = (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T y := hfst
      _ = pullback.fst ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom y) := by
        simpa only [NatTrans.comp_app, CategoryTheory.comp_apply] using
          (congrArg (fun k => k y)
            (pullbackObjIso_hom_comp_fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)).symm
  · calc
      _ = pullback.snd ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom x) := by rfl
      _ = (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T x := by
        simpa only [NatTrans.comp_app, CategoryTheory.comp_apply] using
          congrArg (fun k => k x)
            (pullbackObjIso_hom_comp_snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)
      _ = (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T y := hsnd
      _ = pullback.snd ((coyoneda.map (op src)).app T) ((coyoneda.map (op tgt)).app T)
          ((pullbackObjIso (coyoneda.map (op src)) (coyoneda.map (op tgt)) T).hom y) := by
        simpa only [NatTrans.comp_app, CategoryTheory.comp_apply] using
          (congrArg (fun k => k y)
            (pullbackObjIso_hom_comp_snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) T)).symm

/-- The reverse coyoneda comparison commutes with transitions in the base category. -/
private theorem pullbackCoyonedaInvApp_naturality {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] {T T' : C} (f : T ⟶ T') :
    (coyoneda.obj (op (pushout src tgt))).map f ≫ pullbackCoyonedaInvApp src tgt T' =
      pullbackCoyonedaInvApp src tgt T ≫
        (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).map f := by
  apply ConcreteCategory.ext
  apply TypeCat.Fun.ext
  funext h
  change pullbackCoyonedaInvApp src tgt T' (h ≫ f) =
    (pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).map f
      (pullbackCoyonedaInvApp src tgt T h)
  apply pullbackCoyoneda_point_ext src tgt T'
  · rw [pullbackCoyonedaInvApp_fst]
    calc
      _ = (pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T
          (pullbackCoyonedaInvApp src tgt T h) ≫ f := by
            rw [pullbackCoyonedaInvApp_fst, Category.assoc]
      _ = _ :=
        ((pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt))).naturality_apply
          f (pullbackCoyonedaInvApp src tgt T h)).symm
  · rw [pullbackCoyonedaInvApp_snd]
    calc
      _ = (pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).app T
          (pullbackCoyonedaInvApp src tgt T h) ≫ f := by
            rw [pullbackCoyonedaInvApp_snd, Category.assoc]
      _ = _ :=
        ((pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt))).naturality_apply
          f (pullbackCoyonedaInvApp src tgt T h)).symm

/-- The forward comparison followed by the reverse comparison is the identity at each object. -/
private theorem pullbackCoyonedaHomApp_inv {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C) :
    pullbackCoyonedaHomApp src tgt T ≫ pullbackCoyonedaInvApp src tgt T =
      𝟙 ((pullback (coyoneda.map (op src)) (coyoneda.map (op tgt))).obj T) := by
  apply ConcreteCategory.ext
  apply TypeCat.Fun.ext
  funext x
  change pullbackCoyonedaInvApp src tgt T (pullbackCoyonedaHomApp src tgt T x) = x
  apply pullbackCoyoneda_point_ext src tgt T
  · rw [pullbackCoyonedaInvApp_fst, pullbackCoyonedaHomApp_inl]
  · rw [pullbackCoyonedaInvApp_snd, pullbackCoyonedaHomApp_inr]

/-- The reverse comparison followed by the forward comparison is the identity at each object. -/
private theorem pullbackCoyonedaInvApp_hom {objU objR : C}
    (src tgt : objU ⟶ objR) [HasPushout src tgt] (T : C) :
    pullbackCoyonedaInvApp src tgt T ≫ pullbackCoyonedaHomApp src tgt T =
      𝟙 ((coyoneda.obj (op (pushout src tgt))).obj T) := by
  ext h
  change pullbackCoyonedaHomApp src tgt T (pullbackCoyonedaInvApp src tgt T h) = h
  apply pushout.hom_ext
  · rw [pullbackCoyonedaHomApp_inl, pullbackCoyonedaInvApp_fst]
  · rw [pullbackCoyonedaHomApp_inr, pullbackCoyonedaInvApp_snd]

/-- The fibre product of coyoneda source and target maps is corepresented by the pushout. -/
def pullbackCoyonedaIso {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt] :
    pullback (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≅
      coyoneda.obj (op (pushout src tgt)) where
  hom :=
    { app := pullbackCoyonedaHomApp src tgt
      naturality := by
        intro T T' f
        exact pullbackCoyonedaHomApp_naturality src tgt f }
  inv :=
    { app := pullbackCoyonedaInvApp src tgt
      naturality := by
        intro T T' f
        exact pullbackCoyonedaInvApp_naturality src tgt f }
  hom_inv_id := by
    apply NatTrans.ext
    funext T
    exact pullbackCoyonedaHomApp_inv src tgt T
  inv_hom_id := by
    apply NatTrans.ext
    funext T
    exact pullbackCoyonedaInvApp_hom src tgt T

/-- The forward comparison is given objectwise by `pullbackCoyonedaHomApp`. -/
theorem pullbackCoyonedaIso_hom_app {objU objR : C} (src tgt : objU ⟶ objR)
    [HasPushout src tgt] (T : C) :
    (pullbackCoyonedaIso src tgt).hom.app T = pullbackCoyonedaHomApp src tgt T :=
  rfl

/-- The reverse comparison is given objectwise by `pullbackCoyonedaInvApp`. -/
theorem pullbackCoyonedaIso_inv_app {objU objR : C} (src tgt : objU ⟶ objR)
    [HasPushout src tgt] (T : C) :
    (pullbackCoyonedaIso src tgt).inv.app T = pullbackCoyonedaInvApp src tgt T :=
  rfl

/-- Functor-level composition of a coyoneda presentation, via the pushout comparison. -/
def coyonedaComp {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt) :
    pullback (coyoneda.map (op src)) (coyoneda.map (op tgt)) ⟶ coyoneda.obj (op objR) :=
  (pullbackCoyonedaIso src tgt).hom ≫ coyoneda.map (op comp)

/-- Unfolding of functor-level coyoneda composition. -/
theorem coyonedaComp_def {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt) :
    coyonedaComp src tgt comp =
      (pullbackCoyonedaIso src tgt).hom ≫ coyoneda.map (op comp) :=
  rfl

/-- Morphisms into the pushout correspond bijectively to natural transformations from
the pullback of the coyoneda source and target maps to the arrow functor. -/
theorem coyonedaComp_bijective {U R : C} (s t : U ⟶ R) [HasPushout s t] :
    Function.Bijective (coyonedaComp s t) :=
  by
    constructor
    · intro c₁ c₂ h
      change (pullbackCoyonedaIso s t).hom ≫ coyoneda.map (op c₁) =
        (pullbackCoyonedaIso s t).hom ≫ coyoneda.map (op c₂) at h
      have hmap : coyoneda.map (op c₁) = coyoneda.map (op c₂) :=
        (cancel_epi (pullbackCoyonedaIso s t).hom).mp h
      have hop : op c₁ = op c₂ := Coyoneda.fullyFaithful.map_injective hmap
      exact congrArg unop hop
    · intro cFun
      obtain ⟨q, hq⟩ :=
        Coyoneda.fullyFaithful.map_surjective
          (X := op (pushout s t)) (Y := op R)
          ((pullbackCoyonedaIso s t).inv ≫ cFun)
      refine ⟨q.unop, ?_⟩
      change (pullbackCoyonedaIso s t).hom ≫ coyoneda.map (op q.unop) = cFun
      rw [show op q.unop = q by rfl, hq]
      simp

/-- Every natural transformation from the coyoneda pullback to the arrow functor is
induced by a unique morphism into the pushout. -/
theorem existsUnique_coyonedaComp {U R : C} (s t : U ⟶ R) [HasPushout s t]
    (cFun : pullback (coyoneda.map (op s)) (coyoneda.map (op t)) ⟶ coyoneda.obj (op R)) :
    ∃! c : R ⟶ pushout s t, coyonedaComp s t c = cFun :=
  by
    have hb := coyonedaComp_bijective s t
    rcases hb.2 cFun with ⟨c, hc⟩
    refine ⟨c, hc, ?_⟩
    intro c' hc'
    exact hb.1 (hc'.trans hc.symm)

/-- The groupoid-in-functors laws on a coyoneda quintuple, including the unique identity
and inverse maps required by the bundled carrier. -/
structure CoyonedaGroupoidLaws {objU objR : C} (src tgt : objU ⟶ objR)
    [HasPushout src tgt] (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR)) : Prop where
  /-- The source of a composite is the source of the earlier arrow. -/
  comp_source :
    coyonedaComp src tgt comp ≫ coyoneda.map (op src) =
      pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≫ coyoneda.map (op src)
  /-- The target of a composite is the target of the later arrow. -/
  comp_target :
    coyonedaComp src tgt comp ≫ coyoneda.map (op tgt) =
      pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≫ coyoneda.map (op tgt)
  /-- Identity arrows have the specified source. -/
  identity_source : idMap ≫ coyoneda.map (op src) = 𝟙 (coyoneda.obj (op objU))
  /-- Identity arrows have the specified target. -/
  identity_target : idMap ≫ coyoneda.map (op tgt) = 𝟙 (coyoneda.obj (op objU))
  /-- Inversion exchanges source with target. -/
  inverse_source : invMap ≫ coyoneda.map (op src) = coyoneda.map (op tgt)
  /-- Inversion exchanges target with source. -/
  inverse_target : invMap ≫ coyoneda.map (op tgt) = coyoneda.map (op src)
  /-- Composition is associative on generalized arrows. -/
  associativity :
    ∀ {W : C ⥤ Type v} (a b d : W ⟶ coyoneda.obj (op objR))
      (h_ab : a ≫ coyoneda.map (op src) = b ≫ coyoneda.map (op tgt))
      (h_bd : b ≫ coyoneda.map (op src) = d ≫ coyoneda.map (op tgt))
      (h_ab_d :
        (pullback.lift a b h_ab ≫ coyonedaComp src tgt comp) ≫ coyoneda.map (op src) =
          d ≫ coyoneda.map (op tgt))
      (h_a_bd :
        a ≫ coyoneda.map (op src) =
          (pullback.lift b d h_bd ≫ coyonedaComp src tgt comp) ≫ coyoneda.map (op tgt)),
      pullback.lift (pullback.lift a b h_ab ≫ coyonedaComp src tgt comp) d h_ab_d ≫
          coyonedaComp src tgt comp =
        pullback.lift a (pullback.lift b d h_bd ≫ coyonedaComp src tgt comp) h_a_bd ≫
          coyonedaComp src tgt comp
  /-- Composing an arrow with the identity at its source does not change it. -/
  right_identity :
    ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
      (h :
        a ≫ coyoneda.map (op src) =
          ((a ≫ coyoneda.map (op src)) ≫ idMap) ≫ coyoneda.map (op tgt)),
      pullback.lift a ((a ≫ coyoneda.map (op src)) ≫ idMap) h ≫ coyonedaComp src tgt comp = a
  /-- Composing the identity at the target of an arrow with that arrow does not change it. -/
  left_identity :
    ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
      (h :
        ((a ≫ coyoneda.map (op tgt)) ≫ idMap) ≫ coyoneda.map (op src) =
          a ≫ coyoneda.map (op tgt)),
      pullback.lift ((a ≫ coyoneda.map (op tgt)) ≫ idMap) a h ≫ coyonedaComp src tgt comp = a
  /-- Composing an arrow after its inverse gives the identity at its target. -/
  inverse_comp :
    ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
      (h : a ≫ coyoneda.map (op src) = (a ≫ invMap) ≫ coyoneda.map (op tgt)),
      pullback.lift a (a ≫ invMap) h ≫ coyonedaComp src tgt comp =
        (a ≫ coyoneda.map (op tgt)) ≫ idMap
  /-- Composing the inverse of an arrow after it gives the identity at its source. -/
  comp_inverse :
    ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
      (h : (a ≫ invMap) ≫ coyoneda.map (op src) = a ≫ coyoneda.map (op tgt)),
      pullback.lift (a ≫ invMap) a h ≫ coyonedaComp src tgt comp =
        (a ≫ coyoneda.map (op src)) ≫ idMap

/-- Package the coyoneda groupoid laws from their individual components. -/
theorem CoyonedaGroupoidLaws.of {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (comp_source :
      coyonedaComp src tgt comp ≫ coyoneda.map (op src) =
        pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≫ coyoneda.map (op src))
    (comp_target :
      coyonedaComp src tgt comp ≫ coyoneda.map (op tgt) =
        pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≫ coyoneda.map (op tgt))
    (identity_source : idMap ≫ coyoneda.map (op src) = 𝟙 (coyoneda.obj (op objU)))
    (identity_target : idMap ≫ coyoneda.map (op tgt) = 𝟙 (coyoneda.obj (op objU)))
    (inverse_source : invMap ≫ coyoneda.map (op src) = coyoneda.map (op tgt))
    (inverse_target : invMap ≫ coyoneda.map (op tgt) = coyoneda.map (op src))
    (associativity :
      ∀ {W : C ⥤ Type v} (a b d : W ⟶ coyoneda.obj (op objR))
        (h_ab : a ≫ coyoneda.map (op src) = b ≫ coyoneda.map (op tgt))
        (h_bd : b ≫ coyoneda.map (op src) = d ≫ coyoneda.map (op tgt))
        (h_ab_d :
          (pullback.lift a b h_ab ≫ coyonedaComp src tgt comp) ≫ coyoneda.map (op src) =
            d ≫ coyoneda.map (op tgt))
        (h_a_bd :
          a ≫ coyoneda.map (op src) =
            (pullback.lift b d h_bd ≫ coyonedaComp src tgt comp) ≫ coyoneda.map (op tgt)),
        pullback.lift (pullback.lift a b h_ab ≫ coyonedaComp src tgt comp) d h_ab_d ≫
            coyonedaComp src tgt comp =
          pullback.lift a (pullback.lift b d h_bd ≫ coyonedaComp src tgt comp) h_a_bd ≫
            coyonedaComp src tgt comp)
    (right_identity :
      ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
        (h :
          a ≫ coyoneda.map (op src) =
            ((a ≫ coyoneda.map (op src)) ≫ idMap) ≫ coyoneda.map (op tgt)),
        pullback.lift a ((a ≫ coyoneda.map (op src)) ≫ idMap) h ≫
          coyonedaComp src tgt comp = a)
    (left_identity :
      ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
        (h :
          ((a ≫ coyoneda.map (op tgt)) ≫ idMap) ≫ coyoneda.map (op src) =
            a ≫ coyoneda.map (op tgt)),
        pullback.lift ((a ≫ coyoneda.map (op tgt)) ≫ idMap) a h ≫
          coyonedaComp src tgt comp = a)
    (inverse_comp :
      ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
        (h : a ≫ coyoneda.map (op src) = (a ≫ invMap) ≫ coyoneda.map (op tgt)),
        pullback.lift a (a ≫ invMap) h ≫ coyonedaComp src tgt comp =
          (a ≫ coyoneda.map (op tgt)) ≫ idMap)
    (comp_inverse :
      ∀ {W : C ⥤ Type v} (a : W ⟶ coyoneda.obj (op objR))
        (h : (a ≫ invMap) ≫ coyoneda.map (op src) = a ≫ coyoneda.map (op tgt)),
        pullback.lift (a ≫ invMap) a h ≫ coyonedaComp src tgt comp =
          (a ≫ coyoneda.map (op src)) ≫ idMap) :
    CoyonedaGroupoidLaws src tgt comp idMap invMap where
  comp_source := comp_source
  comp_target := comp_target
  identity_source := identity_source
  identity_target := identity_target
  inverse_source := inverse_source
  inverse_target := inverse_target
  associativity := associativity
  right_identity := right_identity
  left_identity := left_identity
  inverse_comp := inverse_comp
  comp_inverse := comp_inverse

/-- The packaged coyoneda laws recover source, target, identity, and inverse compatibilities. -/
theorem CoyonedaGroupoidLaws.spec {objU objR : C} {src tgt : objU ⟶ objR}
    [HasPushout src tgt] {comp : objR ⟶ pushout src tgt}
    {idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR)}
    {invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR)}
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (coyonedaComp src tgt comp ≫ coyoneda.map (op src) =
        pullback.snd (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≫
          coyoneda.map (op src)) ∧
      (coyonedaComp src tgt comp ≫ coyoneda.map (op tgt) =
        pullback.fst (coyoneda.map (op src)) (coyoneda.map (op tgt)) ≫
          coyoneda.map (op tgt)) ∧
      (idMap ≫ coyoneda.map (op src) = 𝟙 (coyoneda.obj (op objU))) ∧
      (idMap ≫ coyoneda.map (op tgt) = 𝟙 (coyoneda.obj (op objU))) ∧
      (invMap ≫ coyoneda.map (op src) = coyoneda.map (op tgt)) ∧
      (invMap ≫ coyoneda.map (op tgt) = coyoneda.map (op src)) :=
  ⟨laws.comp_source, laws.comp_target, laws.identity_source, laws.identity_target,
    laws.inverse_source, laws.inverse_target⟩

/-- The coyoneda form of a groupoid in functors, presented by morphisms `src, tgt : U ⟶ R`
in `C`, a composition morphism into the pushout, and proofs that the induced quintuple
satisfies the groupoid-in-functors laws. -/
def ofCoyoneda {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    GroupoidInFunctors.{u, v, v} C where
  U := coyoneda.obj (op objU)
  R := coyoneda.obj (op objR)
  s := coyoneda.map (op src)
  t := coyoneda.map (op tgt)
  c := coyonedaComp src tgt comp
  e := idMap
  i := invMap
  comp_source := laws.comp_source
  comp_target := laws.comp_target
  identity_source := laws.identity_source
  identity_target := laws.identity_target
  inverse_source := laws.inverse_source
  inverse_target := laws.inverse_target
  associativity := laws.associativity
  right_identity := laws.right_identity
  left_identity := laws.left_identity
  inverse_comp := laws.inverse_comp
  comp_inverse := laws.comp_inverse

/-- The object functor of a coyoneda presentation is `coyoneda.obj (op U)`. -/
theorem ofCoyoneda_U {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).U = coyoneda.obj (op objU) := rfl

/-- The arrow functor of a coyoneda presentation is `coyoneda.obj (op R)`. -/
theorem ofCoyoneda_R {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).R = coyoneda.obj (op objR) := rfl

/-- The source transformation of a coyoneda presentation is precomposition with `src`. -/
theorem ofCoyoneda_s {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).s = coyoneda.map (op src) := rfl

/-- The target transformation of a coyoneda presentation is precomposition with `tgt`. -/
theorem ofCoyoneda_t {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).t = coyoneda.map (op tgt) := rfl

/-- The composition of a coyoneda presentation is `coyonedaComp src tgt comp`. -/
theorem ofCoyoneda_c {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).c = coyonedaComp src tgt comp := rfl

/-- The identity map of a coyoneda presentation is the supplied identity transformation. -/
theorem ofCoyoneda_e {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).e = idMap := rfl

/-- The inverse map of a coyoneda presentation is the supplied inverse transformation. -/
theorem ofCoyoneda_i {objU objR : C} (src tgt : objU ⟶ objR) [HasPushout src tgt]
    (comp : objR ⟶ pushout src tgt)
    (idMap : coyoneda.obj (op objU) ⟶ coyoneda.obj (op objR))
    (invMap : coyoneda.obj (op objR) ⟶ coyoneda.obj (op objR))
    (laws : CoyonedaGroupoidLaws src tgt comp idMap invMap) :
    (ofCoyoneda src tgt comp idMap invMap laws).i = invMap := rfl

end CategoryTheory.GroupoidInFunctors
