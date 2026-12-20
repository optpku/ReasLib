/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalEquality

/-!
# Compatible local morphisms in the separated stage

The morphism carrier is a covering sieve together with original quotient arrows
from every reindexed source and their compatibility under further restriction.
Composition uses the original native cover binding and its actual factorization.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory GrothendieckTopology

noncomputable section

universe u v uX vX

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

/-- The actual original object restricted along a covering arrow. -/
def sourceRestriction (a : Separated J p χ) {T : C} (k : T ⟶ p.obj a.obj) : X :=
  (χ.reindexObj k (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))).1

/-- The original Cartesian arrow comparing a two-step restriction with a
one-step restriction; its quotient class is used in matching-family conditions. -/
def refinementArrow (a : Separated J p χ) {T T' : C} (k : T ⟶ p.obj a.obj) (l : T' ⟶ T) :
    sourceRestriction J p χ a (l ≫ k) ⟶ sourceRestriction J p χ a k := by
  let first := χ.reindexLift k (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
  let second := χ.reindexLift (l ≫ k) (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
  exact @Functor.IsStronglyCartesian.map C X _ _ p T (p.obj a.obj)
    first.source a.obj k first.hom first.isStronglyCartesian T' second.source l (l ≫ k)
    rfl second.hom second.isStronglyCartesian.toIsHomLift

/-- The original refinement map retains its displayed base arrow. -/
theorem refinementArrow_isHomLift (a : Separated J p χ) {T T' : C}
    (k : T ⟶ p.obj a.obj) (l : T' ⟶ T) :
    p.IsHomLift l (refinementArrow J p χ a k l) := by
  let first := χ.reindexLift k (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
  let second := χ.reindexLift (l ≫ k) (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
  exact @Functor.IsStronglyCartesian.map_isHomLift C X _ _ p T (p.obj a.obj)
    first.source a.obj k first.hom first.isStronglyCartesian
    T' second.source l (l ≫ k) rfl second.hom second.isStronglyCartesian.toIsHomLift

private theorem refinementArrow_fac (a : Separated J p χ) {T T' : C}
    (k : T ⟶ p.obj a.obj) (l : T' ⟶ T) :
    refinementArrow J p χ a k l ≫ χ.cartesianHom k (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj)) =
      χ.cartesianHom (l ≫ k) (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj)) := by
  let first := χ.reindexLift k (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
  let second := χ.reindexLift (l ≫ k) (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
  exact @Functor.IsStronglyCartesian.fac C X _ _ p T (p.obj a.obj)
    first.source a.obj k first.hom first.isStronglyCartesian T' second.source l (l ≫ k)
    rfl second.hom second.isStronglyCartesian.toIsHomLift

private theorem separated_map_isHomLift {a b : X} {R S : C} (f : R ⟶ S) (φ : a ⟶ b)
    (hφ : p.IsHomLift f φ) :
    (Separated.projection J p χ).IsHomLift f ((Separated.ofOriginal J p χ).map φ) := by
  cases hφ
  exact CategoryTheory.IsHomLift.map (Separated.projection J p χ)
    ((Separated.ofOriginal J p χ).map φ)

private theorem separated_cartesianHom_congr (a : Separated J p χ) {T : C}
    {f g : T ⟶ p.obj a.obj} (h : f = g) :
    eqToHom (congrArg ((Separated.ofOriginal J p χ).obj ∘ sourceRestriction J p χ a) h) ≫
        (Separated.ofOriginal J p χ).map
          (χ.cartesianHom g (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))) =
      (Separated.ofOriginal J p χ).map
        (χ.cartesianHom f (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))) := by
  cases h
  exact Category.id_comp _

/-- A compatible family of local arrows with a fixed base arrow. -/
structure LocalArrow (a b : Separated J p χ) where
  /-- The common base arrow of the local components. -/
  base : p.obj a.obj ⟶ p.obj b.obj
  /-- The covering sieve on which the components are given. -/
  cover : J.Cover (p.obj a.obj)
  /-- The component from the Cartesian restriction along a covering arrow. -/
  component (I : cover.Arrow) :
    (Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a I.f) ⟶ b
  /-- Each component lies over the restriction of the common base arrow. -/
  isHomLift (I : cover.Arrow) :
    (Separated.projection J p χ).IsHomLift (I.f ≫ base) (component I)
  /-- Components agree under further Cartesian restriction. -/
  compatibility (I : cover.Arrow) {T : C} (k : T ⟶ I.Y) :
    (Separated.ofOriginal J p χ).map (refinementArrow J p χ a I.f k) ≫ component I =
      component (I.precomp k)

namespace LocalArrow

private def ofSeparatedComponent {a b : Separated J p χ} (φ : a ⟶ b)
    (I : (⊤ : J.Cover (p.obj a.obj)).Arrow) :
    (Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a I.f) ⟶ b :=
  (Separated.ofOriginal J p χ).map
    (χ.cartesianHom I.f (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))) ≫ φ

private theorem ofSeparated_laws {a b : Separated J p χ} (φ : a ⟶ b) :
    (∀ I : (⊤ : J.Cover (p.obj a.obj)).Arrow,
      (Separated.projection J p χ).IsHomLift
        (I.f ≫ (Separated.projection J p χ).map φ) (ofSeparatedComponent J p χ φ I)) ∧
    (∀ (I : (⊤ : J.Cover (p.obj a.obj)).Arrow) {T : C} (k : T ⟶ I.Y),
      (Separated.ofOriginal J p χ).map (refinementArrow J p χ a I.f k) ≫
        ofSeparatedComponent J p χ φ I = ofSeparatedComponent J p χ φ (I.precomp k)) := by
  constructor
  · intro I
    have h : (Separated.projection J p χ).IsHomLift I.f
        ((Separated.ofOriginal J p χ).map
          (χ.cartesianHom I.f (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj)))) :=
      separated_map_isHomLift J p χ _ _
        (χ.reindexLift I.f (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))).isStronglyCartesian.toIsHomLift
    exact @IsHomLift.comp _ _ _ _ (Separated.projection J p χ) _ _ _ _ _ _ _ _ _ _ h
      (.map φ)
  · intro I T k
    let F := Separated.ofOriginal J p χ
    let f := refinementArrow J p χ a I.f k
    let g := χ.cartesianHom I.f (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))
    have reassociate :
        F.map f ≫ ofSeparatedComponent J p χ φ I = (F.map f ≫ F.map g) ≫ φ :=
      (Category.assoc (F.map f) (F.map g) φ).symm
    have mapComposition : (F.map f ≫ F.map g) ≫ φ = F.map (f ≫ g) ≫ φ :=
      congrArg (fun h => h ≫ φ) (F.map_comp f g).symm
    have mapRefinement :
        F.map (f ≫ g) ≫ φ = ofSeparatedComponent J p χ φ (I.precomp k) := by
      change F.map (f ≫ g) ≫ φ =
        F.map (χ.cartesianHom (k ≫ I.f) (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))) ≫ φ
      exact congrArg (fun h => F.map h ≫ φ) (refinementArrow_fac J p χ a I.f k)
    exact Eq.trans reassociate (Eq.trans mapComposition mapRefinement)

/-- A separated arrow becomes the matching family on the maximal cover. -/
def ofSeparated {a b : Separated J p χ} (φ : a ⟶ b) : LocalArrow J p χ a b where
  base := (Separated.projection J p χ).map φ
  cover := ⊤
  component := ofSeparatedComponent J p χ φ
  isHomLift := (ofSeparated_laws J p χ φ).1
  compatibility := (ofSeparated_laws J p χ φ).2

/-- The actual factor of one local component into the original reindexed
target, obtained from its stored quotient Cartesian witness. -/
def toTargetRestriction {a b : Separated J p χ} (φ : LocalArrow J p χ a b)
    (I : φ.cover.Arrow) :
    (Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a I.f) ⟶
      (Separated.ofOriginal J p χ).obj (sourceRestriction J p χ b (I.f ≫ φ.base)) := by
  let target := χ.reindexLift (I.f ≫ φ.base) (⟨b.obj, rfl⟩ : p.Fiber (p.obj b.obj))
  let strong := @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
    target.source b.obj _ _ (I.f ≫ φ.base) target.hom target.isStronglyCartesian
  let cartesian : (Separated.projection J p χ).IsCartesian (I.f ≫ φ.base)
      ((Separated.ofOriginal J p χ).map target.hom) :=
    @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
      C (Separated J p χ) _ _ (Separated.projection J p χ) _ _
      ((Separated.ofOriginal J p χ).obj target.source) b
      (I.f ≫ φ.base) ((Separated.ofOriginal J p χ).map target.hom) strong
  exact @Functor.IsCartesian.map C (Separated J p χ) _ _ (Separated.projection J p χ)
    I.Y (p.obj b.obj) ((Separated.ofOriginal J p χ).obj target.source) b
    (I.f ≫ φ.base) ((Separated.ofOriginal J p χ).map target.hom) cartesian
    ((Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a I.f)) (φ.component I) (φ.isHomLift I)

private def compComponent {a b c : Separated J p χ} (φ : LocalArrow J p χ a b)
    (ψ : LocalArrow J p χ b c)
    (K : (φ.cover.bind (fun I ↦ ψ.cover.pullback (I.f ≫ φ.base))).Arrow) :
    (Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a K.f) ⟶ c := by
  let I := K.fromMiddle
  let L := K.toMiddle
  let h := K.toMiddleHom
  let target := χ.reindexLift L.base.f (⟨b.obj, rfl⟩ : p.Fiber (p.obj b.obj))
  let strong := @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
    target.source b.obj _ _ L.base.f target.hom target.isStronglyCartesian
  let cartesian : (Separated.projection J p χ).IsCartesian L.base.f
      ((Separated.ofOriginal J p χ).map target.hom) :=
    @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
      C (Separated J p χ) _ _ (Separated.projection J p χ) _ _
      ((Separated.ofOriginal J p χ).obj target.source) b
      L.base.f ((Separated.ofOriginal J p χ).map target.hom) strong
  let numerator := (Separated.ofOriginal J p χ).map
    (refinementArrow J p χ a I.f h) ≫ φ.component I
  let numerator_lift : (Separated.projection J p χ).IsHomLift L.base.f numerator := by
    have h_ref : p.IsHomLift h (refinementArrow J p χ a I.f h) :=
      refinementArrow_isHomLift J p χ a I.f h
    have h_ref' : (Separated.projection J p χ).IsHomLift h
        ((Separated.ofOriginal J p χ).map (refinementArrow J p χ a I.f h)) :=
      @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor p)
        (BasedCategory.ofFunctor (Separated.projection J p χ))
        (Separated.comparison J p χ).toBasedFunctor K.Y I.Y
        (sourceRestriction J p χ a (h ≫ I.f)) (sourceRestriction J p χ a I.f)
        h (refinementArrow J p χ a I.f h) h_ref
    have h_comp : (Separated.projection J p χ).IsHomLift
        (h ≫ (I.f ≫ φ.base)) numerator :=
      @IsHomLift.comp C (Separated J p χ) _ _ (Separated.projection J p χ)
        K.Y I.Y (p.obj b.obj)
        ((Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a (h ≫ I.f)))
        ((Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a I.f)) b
        h (I.f ≫ φ.base)
        ((Separated.ofOriginal J p χ).map (refinementArrow J p χ a I.f h))
        (φ.component I) h_ref' (φ.isHomLift I)
    have base_eq : h ≫ (I.f ≫ φ.base) = L.base.f := by
      rfl
    exact base_eq ▸ h_comp
  let factorArrow := @Functor.IsCartesian.map C (Separated J p χ) _ _
    (Separated.projection J p χ) K.Y (p.obj b.obj)
    ((Separated.ofOriginal J p χ).obj target.source) b L.base.f
    ((Separated.ofOriginal J p χ).map target.hom) cartesian
    ((Separated.ofOriginal J p χ).obj (sourceRestriction J p χ a (h ≫ I.f))) numerator numerator_lift
  exact eqToHom (congrArg ((Separated.ofOriginal J p χ).obj ∘ sourceRestriction J p χ a)
    K.middle_spec.symm) ≫ factorArrow ≫ ψ.component L.base

set_option backward.isDefEq.respectTransparency false in
private theorem comp_ofSeparatedComponent {a b c : Separated J p χ} (f : a ⟶ b) (g : b ⟶ c)
    (K : ((ofSeparated J p χ f).cover.bind
      (fun I ↦ (ofSeparated J p χ g).cover.pullback (I.f ≫ (ofSeparated J p χ f).base))).Arrow) :
    compComponent J p χ (ofSeparated J p χ f) (ofSeparated J p χ g) K =
      (Separated.ofOriginal J p χ).map
        (χ.cartesianHom K.f (⟨a.obj, rfl⟩ : p.Fiber (p.obj a.obj))) ≫ (f ≫ g) := by
  let target := χ.reindexLift K.toMiddle.base.f (⟨b.obj, rfl⟩ : p.Fiber (p.obj b.obj))
  letI := @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
    target.source b.obj _ _ K.toMiddle.base.f target.hom target.isStronglyCartesian
  letI := separated_map_isHomLift J p χ K.toMiddleHom
    (refinementArrow J p χ a K.fromMiddle.f K.toMiddleHom)
    (refinementArrow_isHomLift J p χ a K.fromMiddle.f K.toMiddleHom)
  letI := (ofSeparated J p χ f).isHomLift K.fromMiddle
  letI : (Separated.projection J p χ).IsHomLift K.toMiddle.base.f
      ((Separated.ofOriginal J p χ).map (refinementArrow J p χ a K.fromMiddle.f K.toMiddleHom) ≫
        (ofSeparated J p χ f).component K.fromMiddle) :=
    CategoryTheory.IsHomLift.comp (Separated.projection J p χ) K.toMiddleHom
      (K.fromMiddle.f ≫ (ofSeparated J p χ f).base) _ _
  simp only [compComponent, ofSeparated, ofSeparatedComponent, Functor.Cleavage.cartesianHom,
    Category.assoc, Functor.IsCartesian.fac_assoc]
  have hfac := refinementArrow_fac J p χ a K.fromMiddle.f K.toMiddleHom
  dsimp only [Functor.Cleavage.cartesianHom] at hfac
  rw [← Functor.map_comp_assoc, hfac]
  have hcongr := separated_cartesianHom_congr J p χ a K.middle_spec.symm
  dsimp only [Functor.Cleavage.cartesianHom] at hcongr
  simpa only [Category.assoc, Cover.Arrow.fromMiddle, Function.comp_apply] using
    congrArg (fun t ↦ t ≫ (f ≫ g)) hcongr

end LocalArrow

namespace LocalArrow

/-- Two local arrows agree when their base arrows and all their restrictions
to common refinements agree in the separated category. -/
def Equivalent {a b : Separated J p χ} (φ ψ : LocalArrow J p χ a b) : Prop :=
  φ.base = ψ.base ∧ ∀ (I : φ.cover.Arrow) (L : ψ.cover.Arrow) {T : C}
    (k : T ⟶ I.Y) (l : T ⟶ L.Y) (h : k ≫ I.f = l ≫ L.f),
    (Separated.ofOriginal J p χ).map (refinementArrow J p χ a I.f k) ≫ φ.component I =
      eqToHom (congrArg ((Separated.ofOriginal J p χ).obj ∘ sourceRestriction J p χ a) h) ≫
        (Separated.ofOriginal J p χ).map (refinementArrow J p χ a L.f l) ≫ ψ.component L

end LocalArrow

/-- The local-morphism stage retains an original object in its separated form. -/
structure LocalizedData (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage) where
  /-- The underlying separated object. -/
  obj : Separated J p χ

namespace LocalizedData

end LocalizedData

namespace Localized

private theorem rawFactor_piece_isHomLift {a b : X} {R S : C} (f : R ⟶ S) (φ : a ⟶ b)
    [hφ : p.IsStronglyCartesian f φ] {c : Separated J p χ}
    (numerator : LocalArrow J p χ c ((Separated.ofOriginal J p χ).obj b))
    (I : numerator.cover.Arrow) :
    (Separated.projection J p χ).IsHomLift
      (I.f ≫ numerator.base ≫ eqToHom (@IsHomLift.codomain_eq C X _ _ p R S a b f φ hφ.toIsHomLift))
      (numerator.component I) := by
  simpa only [Category.assoc] using
    (IsHomLift.lift_comp_eqToHom_iff (Separated.projection J p χ)
      (I.f ≫ numerator.base) (numerator.component I)
      (@IsHomLift.codomain_eq C X _ _ p R S a b f φ hφ.toIsHomLift)).2
        (numerator.isHomLift I)

namespace CoverFamily

end CoverFamily

end Localized

end CategoryTheory.Functor.StackificationConstruction
