/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.MeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.FunctionField
public import ReasLib.Topology.Presheaf.Localization
public import ReasLib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Meromorphic sheaves on integral schemes

On an integral scheme, meromorphic functions and meromorphic sections of a quasicoherent module
form constant sheaves with values at the generic point.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open scoped ChangeOfRings nonZeroDivisors

noncomputable section

universe u v

/-- The stalk of the unit from a sheaf to the skyscraper at a specializing point is the
specialization map after the canonical skyscraper-stalk identification. -/
private theorem stalk_unitToSkyscraper_comp_stalkIso
    {Y : TopCat.{u}} {C : Type v} [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    (F : TopCat.Sheaf C Y) (y x : Y) (h : Specializes y x) :
    (TopCat.Presheaf.stalkFunctor C x).map
        ((TopCat.Sheaf.Skyscraper.stalkAdjunction y).unit.app F).hom ≫
        (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y
          (TopCat.Presheaf.stalk F.1 y) h).hom =
      TopCat.Presheaf.stalkSpecializes F.1 h := by
  classical
  apply TopCat.Presheaf.stalk_hom_ext F.1
  intro U hxU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  simp only [TopCat.Sheaf.Skyscraper.stalkAdjunction,
    stalkSkyscraperSheafAdjunction,
    StalkSkyscraperPresheafAdjunctionAuxs.unit_app,
    StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app]
  erw [dif_pos (h.mem_open U.isOpen hxU)]
  simp only [Functor.id_obj]
  erw [Category.id_comp]
  change (F.presheaf.germ U y _ ≫ eqToHom _) ≫
      (TopCat.Sheaf.Skyscraper.atPoint y
        (F.presheaf.stalk y)).presheaf.germ U x hxU ≫
        (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y
          (F.presheaf.stalk y) h).hom =
    F.presheaf.germ U x hxU ≫ F.presheaf.stalkSpecializes h
  rw [F.presheaf.germ_stalkSpecializes]
  dsimp only [TopCat.Sheaf.Skyscraper.atPoint,
    TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes, skyscraperSheaf,
    TopCat.Sheaf.presheaf]
  simp only [Category.assoc, germ_skyscraperPresheafStalkOfSpecializes_hom]
  erw [eqToHom_trans]
  rw [eqToHom_refl, Category.comp_id]

/-- The stalk of the presheaf-to-skyscraper adjunction unit becomes the specialization map under
the canonical skyscraper-stalk identification. -/
private theorem stalk_presheafUnitToSkyscraper_comp_stalkIso
    {Y : TopCat.{u}} {C : Type v} [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    (P : Y.Presheaf C) (y x : Y) (h : Specializes y x) :
    (TopCat.Presheaf.stalkFunctor C x).map
        ((TopCat.Sheaf.Skyscraper.presheafStalkAdjunction y).unit.app P) ≫
        (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y (P.stalk y) h).hom =
      P.stalkSpecializes h := by
  classical
  apply TopCat.Presheaf.stalk_hom_ext P
  intro U hxU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  simp only [TopCat.Sheaf.Skyscraper.presheafStalkAdjunction,
    skyscraperSheafForgetAdjunction, skyscraperPresheafStalkAdjunction,
    StalkSkyscraperPresheafAdjunctionAuxs.unit_app,
    StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app]
  erw [dif_pos (h.mem_open U.isOpen hxU)]
  simp only [Functor.id_obj]
  erw [Category.id_comp]
  change (P.germ U y _ ≫ eqToHom _) ≫
      (TopCat.Sheaf.Skyscraper.atPoint y (P.stalk y)).presheaf.germ U x hxU ≫
        (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y (P.stalk y) h).hom =
    P.germ U x hxU ≫ P.stalkSpecializes h
  rw [P.germ_stalkSpecializes]
  dsimp only [TopCat.Sheaf.Skyscraper.atPoint,
    TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes, skyscraperSheaf,
    TopCat.Sheaf.presheaf]
  simp only [Category.assoc, germ_skyscraperPresheafStalkOfSpecializes_hom]
  erw [eqToHom_trans]
  rw [eqToHom_refl, Category.comp_id]

/-- The canonical stalk identification for a skyscraper sheaf is natural in its value. -/
private theorem stalk_skyscraper_map_comp_stalkIso
    {Y : TopCat.{u}} {C : Type v} [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    (y x : Y) (h : Specializes y x) {A B : C} (f : A ⟶ B) :
    (TopCat.Presheaf.stalkFunctor C x).map
        ((TopCat.Sheaf.Skyscraper.functor y).map f).hom ≫
        (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y B h).hom =
      (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y A h).hom ≫ f := by
  classical
  apply TopCat.Presheaf.stalk_hom_ext
    (TopCat.Sheaf.Skyscraper.atPoint y A).presheaf
  intro U hxU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  dsimp only [TopCat.Sheaf.Skyscraper.functor, skyscraperSheafFunctor,
    skyscraperPresheafFunctor, ObjectProperty.homMk,
    SkyscraperPresheafFunctor.map', SkyscraperPresheafFunctor.map'_app]
  erw [dif_pos (h.mem_open U.isOpen hxU)]
  dsimp only [TopCat.Sheaf.Skyscraper.atPoint,
    TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes, skyscraperSheaf,
    TopCat.Sheaf.presheaf]
  erw [germ_skyscraperPresheafStalkOfSpecializes_hom_assoc,
    germ_skyscraperPresheafStalkOfSpecializes_hom]
  let hy : y ∈ U := h.mem_open U.isOpen hxU
  let hA : (skyscraperPresheaf y A).obj (op U) = A := if_pos hy
  let hB : (skyscraperPresheaf y B).obj (op U) = B := if_pos hy
  change (eqToHom hA ≫ f ≫ eqToHom hB.symm) ≫ eqToHom hB =
    eqToHom hA ≫ f
  simp

/-- The stalk of a constant presheaf is canonically its constant value. -/
private noncomputable def constantPresheafStalkIso
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasColimits C] (A : C) (x : Y) :
    TopCat.Presheaf.stalk ((Functor.const (Opens Y)ᵒᵖ).obj A) x ≅ A := by
  let P : Y.Presheaf C := (Functor.const (Opens Y)ᵒᵖ).obj A
  let c : CategoryTheory.Limits.Cocone
      ((OpenNhds.inclusion x).op ⋙ P) :=
    CategoryTheory.Limits.Cocone.mk A
      { app := fun _ ↦ 𝟙 A
        naturality := fun _ _ _ ↦ by
          change 𝟙 A ≫ 𝟙 A = 𝟙 A ≫ 𝟙 A
          simp }
  let q : P.stalk x ⟶ A := CategoryTheory.Limits.colimit.desc _ c
  refine
    { hom := q
      inv := P.Γgerm x
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply TopCat.Presheaf.stalk_hom_ext P
    intro U hxU
    erw [← Category.assoc]
    dsimp only [q, TopCat.Presheaf.germ]
    erw [CategoryTheory.Limits.colimit.ι_desc]
    dsimp only [c]
    erw [Category.id_comp, Category.comp_id]
    have e :=
      (P.map_germ_eq_Γgerm (i := homOfLE (show U ≤ ⊤ from le_top)) x hxU).symm
    erw [Category.id_comp] at e
    exact eq_of_heq (heq_of_eq e)
  · change P.Γgerm x ≫ q = 𝟙 A
    dsimp only [TopCat.Presheaf.Γgerm, q]
    erw [CategoryTheory.Limits.colimit.ι_desc]

/-- Specialization between stalks of a constant presheaf is the identity after the canonical
identifications with its value. -/
private theorem constantPresheaf_stalkSpecializes_comp_stalkIso
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasColimits C] (A : C) (y x : Y)
    (h : Specializes y x) :
    TopCat.Presheaf.stalkSpecializes
        ((Functor.const (Opens Y)ᵒᵖ).obj A) h ≫
        (constantPresheafStalkIso Y C A y).hom =
      (constantPresheafStalkIso Y C A x).hom := by
  let P : Y.Presheaf C := (Functor.const (Opens Y)ᵒᵖ).obj A
  apply TopCat.Presheaf.stalk_hom_ext P
  intro U hxU
  erw [P.germ_stalkSpecializes_assoc]
  dsimp only [constantPresheafStalkIso]
  erw [CategoryTheory.Limits.colimit.ι_desc,
    CategoryTheory.Limits.colimit.ι_desc]

/-- The constant presheaf maps canonically to the skyscraper at any point with the same value. -/
private noncomputable def constantPresheafToSkyscraper
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    (A : C) (y : Y) :
    (Functor.const (Opens Y)ᵒᵖ).obj A ⟶
      (TopCat.Sheaf.Skyscraper.atPoint y A).presheaf :=
  (TopCat.Sheaf.Skyscraper.presheafStalkAdjunction y).unit.app
      ((Functor.const (Opens Y)ᵒᵖ).obj A) ≫
    ((TopCat.Sheaf.Skyscraper.functor y).map
      (constantPresheafStalkIso Y C A y).hom).hom

/-- On every specialization of the support point, the stalk of the constant-presheaf comparison
is the canonical constant-stalk isomorphism. -/
private theorem stalk_constantPresheafToSkyscraper_comp_stalkIso
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    (A : C) (y x : Y) (h : Specializes y x) :
    (TopCat.Presheaf.stalkFunctor C x).map
        (constantPresheafToSkyscraper Y C A y) ≫
      (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y A h).hom =
      (constantPresheafStalkIso Y C A x).hom := by
  rw [constantPresheafToSkyscraper]
  erw [Functor.map_comp, Category.assoc,
    stalk_skyscraper_map_comp_stalkIso, ← Category.assoc,
    stalk_presheafUnitToSkyscraper_comp_stalkIso,
    constantPresheaf_stalkSpecializes_comp_stalkIso]

/-- The constant sheaf maps canonically to the skyscraper sheaf at any point with the same
value. -/
private noncomputable def constantSheafToSkyscraper
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    [HasWeakSheafify (Opens.grothendieckTopology Y) C]
    (A : C) (y : Y) :
    (constantSheaf (Opens.grothendieckTopology Y) C).obj A ⟶
      TopCat.Sheaf.Skyscraper.atPoint y A :=
  Sheaf.homEquiv.symm <|
    sheafifyLift (Opens.grothendieckTopology Y)
      (constantPresheafToSkyscraper Y C A y)
      (TopCat.Sheaf.Skyscraper.atPoint y A).property

/-- The constant-sheaf-to-skyscraper comparison extends the canonical presheaf comparison. -/
private theorem constantSheafToSkyscraper_fac
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    [HasWeakSheafify (Opens.grothendieckTopology Y) C]
    (A : C) (y : Y) :
    toSheafify (Opens.grothendieckTopology Y)
        ((Functor.const (Opens Y)ᵒᵖ).obj A) ≫
        (constantSheafToSkyscraper Y C A y).hom =
      constantPresheafToSkyscraper Y C A y := by
  exact toSheafify_sheafifyLift _ _ _

/-- On every specialization of the support point, the sheafified constant comparison is an
isomorphism on stalks. -/
private theorem stalk_constantSheafToSkyscraper_comp_stalkIso
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    [HasWeakSheafify (Opens.grothendieckTopology Y) C]
    (A : C) (y x : Y) (h : Specializes y x) :
    (TopCat.Presheaf.stalkFunctor C x).map
        (toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj A)) ≫
      (TopCat.Presheaf.stalkFunctor C x).map
          (constantSheafToSkyscraper Y C A y).hom ≫
        (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y A h).hom =
      (constantPresheafStalkIso Y C A x).hom := by
  erw [← Category.assoc, ← Functor.map_comp,
    constantSheafToSkyscraper_fac,
    stalk_constantPresheafToSkyscraper_comp_stalkIso]

/-- A skyscraper supported at a point specializing to every point is the corresponding constant
sheaf. -/
private theorem skyscraper_isIsomorphic_constantSheaf_of_specializes
    (Y : TopCat.{u}) (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasLimits C]
    [CategoryTheory.Limits.HasColimits C]
    [HasWeakSheafify (Opens.grothendieckTopology Y) C]
    {FC : C → C → Type u} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)]
    [ConcreteCategory.{u} C FC]
    [CategoryTheory.Limits.PreservesLimits (forget C)]
    [(forget C).ReflectsIsomorphisms]
    [CategoryTheory.Limits.PreservesFilteredColimits
      (forget C)]
    (A : C) (y : Y) (hy : ∀ x : Y, Specializes y x) :
    IsIsomorphic (TopCat.Sheaf.Skyscraper.atPoint y A)
      ((constantSheaf (Opens.grothendieckTopology Y) C).obj A) := by
  let c := constantSheafToSkyscraper Y C A y
  have hc_stalk (x : Y) :
      IsIso ((TopCat.Presheaf.stalkFunctor C x).map c.hom) := by
    let a := (TopCat.Presheaf.stalkFunctor C x).map
      (toSheafify (Opens.grothendieckTopology Y)
        ((Functor.const (Opens Y)ᵒᵖ).obj A))
    let b := (TopCat.Presheaf.stalkFunctor C x).map c.hom
    let s := (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes y A (hy x)).hom
    -- Local instance justification (proof-local temporary data): sheafification preserves the
    -- stalk of the constant presheaf.
    letI : IsIso a := by
      dsimp only [a]
      exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
        x C ((Functor.const (Opens Y)ᵒᵖ).obj A)
    -- Local instance justification (proof-local temporary data): use the canonical skyscraper
    -- stalk isomorphism at a specialization of its support.
    letI : IsIso s := by
      dsimp only [s]
      infer_instance
    -- Local instance justification (proof-local temporary data): use the explicit constant
    -- presheaf stalk isomorphism.
    letI : IsIso (constantPresheafStalkIso Y C A x).hom := by
      infer_instance
    have habs : a ≫ b ≫ s = (constantPresheafStalkIso Y C A x).hom := by
      exact stalk_constantSheafToSkyscraper_comp_stalkIso
        Y C A y x (hy x)
    -- Local instance justification (proof-local temporary data): transport isomorphy across the
    -- proved comparison with the constant-presheaf stalk isomorphism.
    letI : IsIso (a ≫ b ≫ s) := by
      rw [habs]
      infer_instance
    -- Local instance justification (proof-local temporary data): cancel the sheafification
    -- comparison from the left.
    letI : IsIso (b ≫ s) := IsIso.of_isIso_comp_left a (b ≫ s)
    exact IsIso.of_isIso_comp_right b s
  -- Local instance justification (proof-local temporary data): register the proved stalkwise
  -- isomorphisms solely to apply the stalkwise isomorphism criterion.
  letI (x : Y) : IsIso ((TopCat.Presheaf.stalkFunctor C x).map c.hom) :=
    hc_stalk x
  have hc : IsIso c := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso c
  exact ⟨(asIso c).symm⟩

/-- On an integral scheme, each meromorphic-function stalk is the total fraction ring of the
corresponding local ring. -/
private theorem meromorphicFunctionStalk_isLocalization
    (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsLocalization (nonZeroDivisors (X.presheaf.stalk x))
      (X.meromorphicFunctionSheaf.presheaf.stalk x) := by
  let T := X.presheaf.submonoidPresheafOfStalk fun y ↦
    nonZeroDivisors (X.presheaf.stalk y)
  have hT : TopCat.Presheaf.SectionLocalization.stalkSubmonoid
      (TopCat.Presheaf.SectionLocalization.ofTopCat T) x =
        nonZeroDivisors (X.presheaf.stalk x) := by
    ext z
    constructor
    · rintro ⟨U, hxU, s, rfl⟩
      have hs : s.1 ∈ ⨅ y : U,
          Submonoid.comap (X.presheaf.germ U y.1 y.2).hom
            (nonZeroDivisors (X.presheaf.stalk y.1)) := s.2
      exact Submonoid.mem_iInf.mp hs ⟨x, hxU⟩
    · intro hz
      obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq z
      refine ⟨U, hxU, ⟨s, ?_⟩, rfl⟩
      change s ∈ ⨅ y : U, Submonoid.comap
        (X.presheaf.germ U y.1 y.2).hom
          (nonZeroDivisors (X.presheaf.stalk y.1))
      apply Submonoid.mem_iInf.mpr
      intro y
      change (X.presheaf.germ U y.1 y.2).hom s ∈
        nonZeroDivisors (X.presheaf.stalk y.1)
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro hy
      have hs : s = 0 := germ_injective_of_isIntegral X y.1 y.2 (by simpa using hy)
      rw [hs, map_zero] at hz
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hz) rfl
  rw [← hT]
  exact TopCat.Presheaf.SectionLocalization.sheafifiedStalkIsLocalization
    (TopCat.Presheaf.SectionLocalization.ofTopCat T) x

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- The meromorphic-function sheaf on an integral scheme is isomorphic to the constant sheaf
with value its function field. -/
theorem meromorphicFunctionSheaf_isIsomorphic_constantFunctionField :
    IsIsomorphic X.meromorphicFunctionSheaf
      ((constantSheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat).obj
        X.functionField) := by
  classical
  let η := genericPoint X
  let F := X.meromorphicFunctionSheaf
  -- Local instance justification (proof-local temporary data): use the proved localization
  -- description at the generic point to form its canonical comparison with the function field.
  letI : IsLocalization (nonZeroDivisors X.functionField) (F.presheaf.stalk η) := by
    exact meromorphicFunctionStalk_isLocalization X η
  let eη : F.presheaf.stalk η ≃ₐ[X.functionField] X.functionField :=
    IsLocalization.algEquiv (nonZeroDivisors X.functionField)
      (F.presheaf.stalk η) X.functionField
  let fη : F.presheaf.stalk η ⟶ X.functionField :=
    CommRingCat.ofHom eη.toRingEquiv.toRingHom
  let φ : F ⟶ TopCat.Sheaf.Skyscraper.atPoint η X.functionField :=
    (TopCat.Sheaf.Skyscraper.stalkAdjunction η).unit.app F ≫
      (TopCat.Sheaf.Skyscraper.functor η).map fη
  have hφ_stalk (x : X) :
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map φ.hom) := by
    let h : Specializes η x := (genericPoint_spec X).specializes trivial
    let g : F.presheaf.stalk x ⟶ X.functionField :=
      F.presheaf.stalkSpecializes h ≫ fη
    -- Local instance justification (proof-local temporary data): use the proved localization
    -- description of the meromorphic stalk at `x`.
    letI : IsLocalization (nonZeroDivisors (X.presheaf.stalk x))
        (F.presheaf.stalk x) := meromorphicFunctionStalk_isLocalization X x
    have hg_bijective : Function.Bijective g := by
      apply IsLocalization.bijective (nonZeroDivisors (X.presheaf.stalk x)) g.hom
      ext r
      change eη
          (F.presheaf.stalkSpecializes h
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
              X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom).hom r)) =
        X.presheaf.stalkSpecializes h r
      have hn := TopCat.Presheaf.stalkSpecializes_stalkFunctor_map
        X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom h
      have hnr := ConcreteCategory.congr_hom hn r
      change
        ((TopCat.Presheaf.stalkFunctor CommRingCat η).map
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom).hom
              (X.presheaf.stalkSpecializes h r) =
          F.presheaf.stalkSpecializes h
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
              X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom).hom r) at hnr
      rw [← hnr]
      exact eη.commutes _
    -- Local instance justification (proof-local temporary data): a bijective morphism in
    -- `CommRingCat` is an isomorphism.
    letI hg : IsIso g := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact hg_bijective
    let s :=
      (TopCat.Sheaf.Skyscraper.stalkIsoOfSpecializes η X.functionField h).hom
    -- Local instance justification (proof-local temporary data): use the canonical skyscraper
    -- stalk isomorphism.
    letI : IsIso s := by
      dsimp only [s]
      infer_instance
    have hcomp :
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map φ.hom ≫ s = g := by
      dsimp only [φ, g]
      erw [Functor.map_comp, Category.assoc,
        stalk_skyscraper_map_comp_stalkIso, ← Category.assoc,
        stalk_unitToSkyscraper_comp_stalkIso]
      rfl
    -- Local instance justification (proof-local temporary data): transport isomorphy across
    -- the computed stalk comparison.
    letI : IsIso
        ((TopCat.Presheaf.stalkFunctor CommRingCat x).map φ.hom ≫ s) := by
      rw [hcomp]
      exact hg
    exact IsIso.of_isIso_comp_right _ s
  -- Local instance justification (proof-local temporary data): register the stalkwise
  -- isomorphisms solely for the stalkwise sheaf-isomorphism criterion.
  letI (x : X.toTopCat) : IsIso
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map φ.hom) := hφ_stalk x
  -- Local instance justification (proof-local temporary data): package the stalkwise result as
  -- an isomorphism of sheaves for the ensuing explicit comparison.
  letI hφ : IsIso φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ
  obtain ⟨e⟩ := skyscraper_isIsomorphic_constantSheaf_of_specializes
    X.toTopCat CommRingCat X.functionField η
      (fun x ↦ (genericPoint_spec X).specializes trivial)
  exact ⟨(@asIso _ _ _ _ φ hφ) ≪≫ e⟩

/-- The meromorphic-function sheaf on an integral scheme is constant. -/
noncomputable instance meromorphicFunctionSheaf_isConstant :
    Sheaf.IsConstant (Opens.grothendieckTopology X.toTopCat)
      X.meromorphicFunctionSheaf := by
  classical
  exact Sheaf.isConstant_of_iso (Opens.grothendieckTopology X.toTopCat)
    (Classical.choice meromorphicFunctionSheaf_isIsomorphic_constantFunctionField)

end AlgebraicGeometry.Scheme
