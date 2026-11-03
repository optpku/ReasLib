/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose

/-!
# Tensor complexes and derived sections on a slice site

Coefficients over the section ring at an object give a tensor presheaf on its slice.
Extension to a sheaf of coefficient rings and module sheafification give the associated
complex; tensor insertion and the derived-sections unit give its canonical comparison.
-/

@[expose] public section

open CategoryTheory Opposite ComplexShape
open SheafOfModules.RingedSite

noncomputable section

-- The exposed constructions use private implementation data; this option permits that
-- module boundary without promoting the intermediate functors to public API.
set_option backward.privateInPublic true

universe u v

namespace RingedSite.Hom.TensorSections

variable {C : Type u} [Category.{v} C]

private def constantModules (U : C) (R : CommRingCat.{max u v}) :
    _root_.ModuleCat.{max u v} R ⥤
      PresheafOfModules.{max u v}
        (((Functor.const (Over U)ᵒᵖ).obj R) ⋙ forget₂ CommRingCat RingCat) where
  obj M :=
    { obj := fun _ ↦ M
      map := fun _ ↦ _root_.ModuleCat.ofHom LinearMap.id
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
  map f :=
    { app := fun _ ↦ f
      naturality := fun _ ↦ by ext; rfl }
  map_id := fun _ ↦ by ext; rfl
  map_comp := fun _ _ ↦ by ext; rfl

private instance constantModules_additive (U : C) (R : CommRingCat.{max u v}) :
    (constantModules U R).Additive where
  map_add := rfl

variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}) (U : C)

/-- Restriction from the section ring at an object to the structure presheaf on its slice. -/
private def sectionMap :
    (Functor.const (Over U)ᵒᵖ).obj (𝒪.obj (op U)) ⟶ (Over.forget U).op ⋙ 𝒪 where
  app V := 𝒪.map V.unop.hom.op
  naturality V W f := by
    change 𝒪.map W.unop.hom.op =
      𝒪.map V.unop.hom.op ≫ 𝒪.map f.unop.left.op
    rw [← 𝒪.map_comp]
    exact congrArg (fun g ↦ 𝒪.map g.op) (Over.w f.unop).symm

variable (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (𝒪τ : Sheaf J CommRingCat.{max u v}) (α : 𝒪 ⟶ 𝒪τ.obj)

private abbrev sliceCoefficients :=
  sectionMap 𝒪 U ≫ Functor.whiskerLeft (Over.forget U).op α

private abbrev coefficientMap :=
  ((sliceCoefficients 𝒪 U J 𝒪τ α).app (op (Over.mk (𝟙 U)))).hom

private abbrev sliceRingSheaf := ringSheaf (J.over U) (𝒪τ.over U)

private instance fixedSheafification_additive :
    (moduleSheafification (𝒪τ.over U) :
      PresheafOfModules.{max u v} (sliceRingSheaf U J 𝒪τ).obj ⥤
        SheafOfModules.{max u v} (sliceRingSheaf U J 𝒪τ)).Additive :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (sliceRingSheaf U J 𝒪τ).obj)).left_adjoint_additive

private abbrev scalarRestriction :=
  _root_.ModuleCat.restrictScalars.{max u v} (coefficientMap 𝒪 U J 𝒪τ α)

private def sheafificationUnit :
    𝟭 (PresheafOfModules.{max u v} (sliceRingSheaf U J 𝒪τ).obj) ⟶
      moduleSheafification (𝒪τ.over U) ⋙
        SheafOfModules.forget (sliceRingSheaf U J 𝒪τ) :=
  moduleSheafificationUnit (𝒪τ.over U) ≫
    Functor.whiskerLeft (moduleSheafification (𝒪τ.over U))
      (ValRestriction.natTransInv (𝒪τ.over U))

end RingedSite.Hom.TensorSections
