/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Map
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.CategoryTheory.Sites.Localization.Presheaf
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Augmentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Hypercoverings of a presheaf as terminal hypercoverings of `C / G`

A hypercovering of a set-valued presheaf `G` is converted to a site-level hypercovering of the
terminal presheaf on `C / G` by recording the tautological `G`-sections as objects of
`G.Elementsᵒᵖ`. The reverse conversion projects along `localizationForget`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasEqualizers C] [HasPullbacks C]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

/-- The tautological `G`-section on a formal-coproduct summand, read from an augmentation. -/
def tautologicalSection {K : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G) (i : K.I) :
    G.obj (op (K.obj i)) :=
  (α.app (op (K.obj i))) (K.toPresheafObjMk (op (K.obj i)) i (𝟙 _))

/-- The object of `C / G` associated to a formal-coproduct summand and its tautological
`G`-section. -/
def toElementsObj {K : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G) (i : K.I) :
    G.Elementsᵒᵖ :=
  op (G.elementsMk (op (K.obj i)) (tautologicalSection α i))

/-- Convert a formal coproduct over `C` with an augmentation to `G` into a formal coproduct
of objects of `C / G`. -/
def toElementsFamily {K : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G) :
    FormalCoproduct.{w} G.Elementsᵒᵖ where
  I := K.I
  obj i := toElementsObj α i

/-- The object map of `toElementsFamily` records tautological `G`-sections. -/
theorem toElementsFamily_obj {K : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G) (i : K.I) :
    (toElementsFamily α).obj i = toElementsObj α i :=
  rfl

omit [HasEqualizers C] [HasPullbacks C] in
private theorem presheaf_objMk_map (A : FormalCoproduct.{w} C)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (i : A.I) (g : X.unop ⟶ A.obj i) :
    (FormalCoproduct.toPresheaf.obj A).map f (A.toPresheafObjMk X i g) =
      A.toPresheafObjMk Y i (f.unop ≫ g) := by
  exact (congrArg (fun k ↦ k (ULift.up g))
    ((Sigma.ι (fun j : A.I ↦ uliftYoneda.{w}.obj (A.obj j)) i).naturality f)).symm

omit [HasEqualizers C] [HasPullbacks C] in
private theorem augmentation_objMk_naturality {A : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj A ⟶ G) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (i : A.I) (g : X.unop ⟶ A.obj i) :
    G.map f (α.app X (A.toPresheafObjMk X i g)) =
      α.app Y (A.toPresheafObjMk Y i (f.unop ≫ g)) := by
  rw [← α.naturality_apply, presheaf_objMk_map]

omit [HasEqualizers C] [HasPullbacks C] in
private theorem presheaf_map_objMk {A B : FormalCoproduct.{w} C} (φ : A ⟶ B)
    (X : Cᵒᵖ) (i : A.I) (g : X.unop ⟶ A.obj i) :
    (FormalCoproduct.toPresheaf.map φ).app X (A.toPresheafObjMk X i g) =
      B.toPresheafObjMk X (φ.f i) (g ≫ φ.φ i) := by
  exact congrArg (fun η ↦ η.app X (ULift.up g))
    (Sigma.ι_comp_desc (fun j ↦ uliftYoneda.{w}.map (φ.φ j) ≫
      Sigma.ι (fun k : B.I ↦ uliftYoneda.{w}.obj (B.obj k)) (φ.f j)) i)

omit [HasEqualizers C] [HasPullbacks C] in
private theorem presheafObjEquiv_objMk (A : FormalCoproduct.{w} C) (X : Cᵒᵖ)
    (i : A.I) (g : X.unop ⟶ A.obj i) :
    A.toPresheafObjEquiv X (A.toPresheafObjMk X i g) = ⟨i, g⟩ := by
  have h :
      (Sigma.ι (fun j : A.I ↦ uliftYoneda.{w}.obj (A.obj j)) i).app X ≫
        ((sigmaObjIso (fun j : A.I ↦ uliftYoneda.{w}.obj (A.obj j)) X).hom ≫
          (Types.coproductIso (fun j : A.I ↦ ULift.{w} (X.unop ⟶ A.obj j))).hom) =
      TypeCat.ofHom (fun x ↦ ⟨i, x⟩) := by
    rw [ι_comp_sigmaObjIso_hom_assoc, Types.coproductIso_ι_comp_hom]
  exact congrArg (fun f ↦ (Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift)
    (f (ULift.up g))) h

omit [HasEqualizers C] [HasPullbacks C] in
private theorem presheaf_objMk_surjective (A : FormalCoproduct.{w} C) (X : Cᵒᵖ)
    (s : (FormalCoproduct.toPresheaf.obj A).obj X) :
    ∃ (i : A.I) (g : X.unop ⟶ A.obj i), A.toPresheafObjMk X i g = s := by
  obtain ⟨⟨i, g⟩, rfl⟩ := (A.toPresheafObjEquiv X).symm.surjective s
  refine ⟨i, g, (A.toPresheafObjEquiv X).injective ?_⟩
  rw [presheafObjEquiv_objMk, Equiv.apply_symm_apply]

/-- Compatible augmentations give compatible tautological sections on every summand. -/
theorem toElementsFamilyHom_condition {K L : FormalCoproduct.{w} C} (φ : K ⟶ L)
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G)
    (β : FormalCoproduct.toPresheaf.obj L ⟶ G)
    (h : FormalCoproduct.toPresheaf.map φ ≫ β = α) (i : K.I) :
    G.map (φ.φ i).op (tautologicalSection β (φ.f i)) = tautologicalSection α i := by
  simpa only [tautologicalSection, augmentation_objMk_naturality, Category.comp_id,
    NatTrans.comp_app, types_comp_apply, presheaf_map_objMk, Category.id_comp, Quiver.Hom.unop_op] using
    congrArg (fun η ↦ η.app (op (K.obj i))
      (K.toPresheafObjMk (op (K.obj i)) i (𝟙 _))) h

/-- A morphism compatible with augmentations induces a morphism of localized families. -/
def toElementsFamilyHom {K L : FormalCoproduct.{w} C} (φ : K ⟶ L)
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G)
    (β : FormalCoproduct.toPresheaf.obj L ⟶ G)
    (h : FormalCoproduct.toPresheaf.map φ ≫ β = α) :
    toElementsFamily α ⟶ toElementsFamily β where
  f := φ.f
  φ i := (Functor.Elements.homMk
    (x := (toElementsObj β (φ.f i)).unop) (y := (toElementsObj α i).unop)
    (φ.φ i).op (toElementsFamilyHom_condition φ α β h i)).op

/-- `toElementsFamilyHom` retains the reindexing function of the original morphism. -/
theorem toElementsFamilyHom_f {K L : FormalCoproduct.{w} C} (φ : K ⟶ L)
    (α : FormalCoproduct.toPresheaf.obj K ⟶ G)
    (β : FormalCoproduct.toPresheaf.obj L ⟶ G)
    (h : FormalCoproduct.toPresheaf.map φ ≫ β = α) :
    (toElementsFamilyHom φ α β h).f = φ.f :=
  rfl

variable {K}

/-- Project a formal coproduct of objects of `C / G` to a formal coproduct in `C`. -/
def ofElementsFamily (L : FormalCoproduct.{w} G.Elementsᵒᵖ) :
    FormalCoproduct.{w} C :=
  FormalCoproduct.mapObj (Presheaf.localizationForget G) L

/-- The augmentation reconstructed from the elements of a localized family is natural. -/
theorem ofElementsAugmentation_naturality (L : FormalCoproduct.{w} G.Elementsᵒᵖ)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (FormalCoproduct.toPresheaf.obj (ofElementsFamily L)).map f ≫
      TypeCat.ofHom (fun s ↦
      let σ := (ofElementsFamily L).toPresheafObjEquiv Y s
      G.map σ.2.op (L.obj σ.1).unop.2) =
    TypeCat.ofHom (fun s ↦
      let σ := (ofElementsFamily L).toPresheafObjEquiv X s
      G.map σ.2.op (L.obj σ.1).unop.2) ≫ G.map f := by
  ext s
  obtain ⟨⟨i, g⟩, rfl⟩ := ((ofElementsFamily L).toPresheafObjEquiv X).symm.surjective s
  have hs : ((ofElementsFamily L).toPresheafObjEquiv X).symm ⟨i, g⟩ =
      (ofElementsFamily L).toPresheafObjMk X i g :=
    ((ofElementsFamily L).toPresheafObjEquiv X).injective (by
      rw [Equiv.apply_symm_apply, presheafObjEquiv_objMk])
  rw [hs]
  change G.map (((ofElementsFamily L).toPresheafObjEquiv Y
      ((FormalCoproduct.toPresheaf.obj (ofElementsFamily L)).map f
        ((ofElementsFamily L).toPresheafObjMk X i g))).2).op
      (L.obj (((ofElementsFamily L).toPresheafObjEquiv Y
        ((FormalCoproduct.toPresheaf.obj (ofElementsFamily L)).map f
          ((ofElementsFamily L).toPresheafObjMk X i g))).1)).unop.2 =
    G.map f (G.map (((ofElementsFamily L).toPresheafObjEquiv X
      ((ofElementsFamily L).toPresheafObjMk X i g)).2).op
        (L.obj (((ofElementsFamily L).toPresheafObjEquiv X
          ((ofElementsFamily L).toPresheafObjMk X i g)).1)).unop.2)
  rw [presheaf_objMk_map, presheafObjEquiv_objMk, presheafObjEquiv_objMk, op_comp]
  exact G.map_comp_apply g.op f (L.obj i).unop.2

/-- The augmentation reconstructed from the tautological sections of a localized family. -/
def ofElementsAugmentation (L : FormalCoproduct.{w} G.Elementsᵒᵖ) :
    FormalCoproduct.toPresheaf.obj (ofElementsFamily L) ⟶ G where
  app X := TypeCat.ofHom (fun s ↦
      let σ := (ofElementsFamily L).toPresheafObjEquiv X s
      G.map σ.2.op (L.obj σ.1).unop.2)
  naturality _ _ f := ofElementsAugmentation_naturality L f

/-- Evaluating `ofElementsAugmentation` on a canonical coproduct summand recovers the
transported tautological section. -/
theorem ofElementsAugmentation_app_objMk (L : FormalCoproduct.{w} G.Elementsᵒᵖ)
    (X : Cᵒᵖ) (i : L.I) (g : X.unop ⟶ (ofElementsFamily L).obj i) :
    (ofElementsAugmentation L).app X
        ((ofElementsFamily L).toPresheafObjMk X i g) =
      G.map g.op (L.obj i).unop.2 := by
  exact congrArg
    (fun σ : Σ j : (ofElementsFamily L).I, X.unop ⟶ (ofElementsFamily L).obj j ↦
      G.map σ.2.op (L.obj σ.1).unop.val)
    (presheafObjEquiv_objMk (ofElementsFamily L) X i g)

private theorem of_toElementsAugmentation {A : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj A ⟶ G) :
    ofElementsAugmentation (toElementsFamily α) = α := by
  ext X s
  obtain ⟨i, g, rfl⟩ := presheaf_objMk_surjective A X s
  calc
    (ofElementsAugmentation (toElementsFamily α)).app X (A.toPresheafObjMk X i g) =
        G.map g.op (tautologicalSection α i) :=
      ofElementsAugmentation_app_objMk (toElementsFamily α) X i g
    _ = α.app X (A.toPresheafObjMk X i g) := by
      simpa only [tautologicalSection, Category.comp_id, Quiver.Hom.unop_op] using
        augmentation_objMk_naturality α g.op i (𝟙 _)

private theorem to_ofElementsFamily (A : FormalCoproduct.{w} G.Elementsᵒᵖ) :
    toElementsFamily (ofElementsAugmentation A) = A := by
  cases A with
  | mk I A =>
    change FormalCoproduct.mk I (fun i ↦ toElementsObj (ofElementsAugmentation ⟨I, A⟩) i) =
      FormalCoproduct.mk I A
    apply congrArg (FormalCoproduct.mk I)
    funext i
    apply Opposite.unop_injective
    let L : FormalCoproduct.{w} G.Elementsᵒᵖ := ⟨I, A⟩
    change G.elementsMk (op ((ofElementsFamily L).obj i))
      (tautologicalSection (ofElementsAugmentation L) i) = (A i).unop
    refine Functor.Elements.ext _ _ rfl ?_
    change G.map (𝟙 _) (tautologicalSection (ofElementsAugmentation L) i) = (A i).unop.val
    rw [G.map_id_apply]
    unfold tautologicalSection
    rw [ofElementsAugmentation_app_objMk, op_id_unop]
    change G.map (𝟙 (A i).unop.1) (A i).unop.val = (A i).unop.val
    exact G.map_id_apply _ _

variable (G)

open CategoryTheory.SemiRepresentableFamily

variable {G} 

/-- Lifting a slice arrow records the section obtained by restriction of its augmentation. -/
def liftSlice {A : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj A ⟶ G) (i : A.I) :
    CategoryTheory.Over (A.obj i) ⥤ CategoryTheory.Over (toElementsObj α i) where
  obj U := CategoryTheory.Over.mk
    (Functor.Elements.homMk (x := (toElementsObj α i).unop)
      (y := G.elementsMk (op U.left) (G.map U.hom.op (tautologicalSection α i)))
      U.hom.op rfl).op
  map {U V} f := CategoryTheory.Over.homMk
    (Functor.Elements.homMk
      (x := G.elementsMk (op V.left) (G.map V.hom.op (tautologicalSection α i)))
      (y := G.elementsMk (op U.left) (G.map U.hom.op (tautologicalSection α i)))
      f.left.op (by
        change G.map f.left.op (G.map V.hom.op (tautologicalSection α i)) =
          G.map U.hom.op (tautologicalSection α i)
        rw [← Functor.map_comp_apply, ← op_comp, CategoryTheory.Over.w])).op
    (by
      apply Quiver.Hom.unop_inj
      apply Functor.Elements.hom_ext
      exact congrArg Quiver.Hom.op (CategoryTheory.Over.w f))
  map_id U := by
    apply CategoryTheory.Over.OverMorphism.ext
    rfl
  map_comp f g := by
    apply CategoryTheory.Over.OverMorphism.ext
    rfl

omit [HasEqualizers C] [HasPullbacks C] in
private theorem liftSlice_project_obj {A : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj A ⟶ G) (i : A.I)
    (U : CategoryTheory.Over (toElementsObj α i)) :
    (liftSlice α i).obj ((CategoryTheory.Over.post (Presheaf.localizationForget G)).obj U) = U := by
  rcases U with ⟨U, ⟨⟨⟩⟩, f⟩
  induction U using Opposite.rec with
  | op U =>
    rcases U with @⟨X, x⟩
    rcases f with ⟨f, hf⟩
    change op (A.obj i) ⟶ X at f
    change G.map f (tautologicalSection α i) = x at hf
    subst x
    rfl

omit [HasEqualizers C] [HasPullbacks C] in
private theorem project_liftSlice {A : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj A ⟶ G) (i : A.I) :
    CategoryTheory.Over.post (X := toElementsObj α i) (Presheaf.localizationForget G) ⋙
      liftSlice α i = 𝟭 _ := by
  fapply CategoryTheory.Functor.hext
  · intro U
    exact liftSlice_project_obj α i U
  · intro U V f
    rcases U with ⟨U, ⟨⟨⟩⟩, u⟩
    rcases V with ⟨V, ⟨⟨⟩⟩, v⟩
    induction U using Opposite.rec with
    | op U =>
      induction V using Opposite.rec with
      | op V =>
        rcases U with @⟨X, x⟩
        rcases V with @⟨Y, y⟩
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        change op (A.obj i) ⟶ X at u
        change op (A.obj i) ⟶ Y at v
        change G.map u (tautologicalSection α i) = x at hu
        change G.map v (tautologicalSection α i) = y at hv
        subst x
        subst y
        apply heq_of_eq
        apply CategoryTheory.Over.OverMorphism.ext
        apply Quiver.Hom.unop_inj
        apply Functor.Elements.hom_ext
        rfl

omit [HasEqualizers C] [HasPullbacks C] in
private theorem liftSlice_project {A : FormalCoproduct.{w} C}
    (α : FormalCoproduct.toPresheaf.obj A ⟶ G) (i : A.I) :
    liftSlice α i ⋙ CategoryTheory.Over.post (Presheaf.localizationForget G) = 𝟭 _ := by
  fapply CategoryTheory.Functor.hext
  · rintro ⟨U, ⟨⟨⟩⟩, u⟩
    rfl
  · rintro ⟨U, ⟨⟨⟩⟩, u⟩ ⟨V, ⟨⟨⟩⟩, v⟩ f
    apply heq_of_eq
    apply CategoryTheory.Over.OverMorphism.ext
    rfl

end CategoryTheory.HypercoveringOf
