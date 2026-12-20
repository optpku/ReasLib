/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

/-!
# Restriction maps for extension of scalars on a fixed site

Let `α : R ⟶ S` be a morphism of presheaves of commutative rings on a category `C`.
For a presheaf of `R`-modules `M`, objectwise extension of scalars gives the
`S.obj U`-module `S.obj U ⊗[R.obj U] M.obj U` at each object `U` of `Cᵒᵖ`.
This file constructs the restriction maps between these modules. For
`i : U ⟶ V` in `Cᵒᵖ`, naturality of `α` identifies the two scalar maps from
`R.obj U` to `S.obj V`. The extension–restriction of scalars adjunction then
gives the map from the extended module at `U` to the extended module at `V`
viewed as an `S.obj U`-module via `S.map i`.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe c v w
namespace PresheafOfModules.SameSiteTensorExtension
variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ CommRingCat.{w}} (α : R ⟶ S)

abbrev ringMap : (R ⋙ forget₂ CommRingCat RingCat) ⟶
    (S ⋙ forget₂ CommRingCat RingCat) :=
  Functor.whiskerRight α (forget₂ CommRingCat RingCat)

theorem square {U V : Cᵒᵖ} (i : U ⟶ V) :
    (α.app V).hom.comp (R.map i).hom = (S.map i).hom.comp (α.app U).hom :=
  congrArg CommRingCat.Hom.hom (α.naturality i)

def restriction (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U) ⟶
      (ModuleCat.restrictScalars (S.map i).hom).obj
        ((ModuleCat.extendScalars (α.app V).hom).obj (M.obj V)) :=
  let target := (ModuleCat.extendScalars (α.app V).hom).obj (M.obj V)
  ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _).symm
    (M.map i ≫
      (ModuleCat.restrictScalars (R.map i).hom).map
        ((ModuleCat.extendRestrictScalarsAdj (α.app V).hom).unit.app (M.obj V)) ≫
      (ModuleCat.restrictScalarsComp'App (R.map i).hom (α.app V).hom
        ((α.app V).hom.comp (R.map i).hom) rfl target).inv ≫
      (eqToIso (congrArg (fun h : R.obj U →+* S.obj V ↦
        (ModuleCat.restrictScalars h).obj target) (square α i))).hom ≫
      (ModuleCat.restrictScalarsComp'App (α.app U).hom (S.map i).hom
        ((S.map i).hom.comp (α.app U).hom) rfl target).hom)

end PresheafOfModules.SameSiteTensorExtension
