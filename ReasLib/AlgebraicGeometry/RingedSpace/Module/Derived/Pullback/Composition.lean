/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import Mathlib.CategoryTheory.Localization.Construction

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

/-!
# Composition of derived pullbacks on ringed spaces

The canonical underived pullback-composition isomorphism is lifted through the unbounded total
left derived functor construction.
-/

open CategoryTheory
open ComplexShape
open AlgebraicGeometry
open SheafOfModules
open scoped RingedSpace.Hom RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

section

variable {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

namespace modulePullbackDerived

/-- The actual path-localization isomorphism of a specified quasi-isomorphism. Its backward
arrow is a formal inverse generator, not a witness selected from an admitted `IsIso`. -/
noncomputable def localizedRoofIso {T : RingedSpace.{u}}
    {A B : CochainComplex T.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B :=
  let W := HomologicalComplex.quasiIso T.Modules (up ℤ)
  let Q := (DerivedCategory.Q : CochainComplex T.Modules ℤ ⥤ DerivedCategory T.Modules)
  let F := Localization.Construction.lift Q (Localization.inverts Q W)
  let e : W.Q ⋙ F ≅ Q := eqToIso (Localization.Construction.fac Q
    (Localization.inverts Q W))
  (e.app A).symm ≪≫ F.mapIso (Localization.Construction.wIso a ha) ≪≫ e.app B

/-- The forward leg of the roof is exactly the image of the original chain map. -/
@[simp] theorem localizedRoofIso_hom {T : RingedSpace.{u}}
    {A B : CochainComplex T.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    (localizedRoofIso a ha).hom = DerivedCategory.Q.map a := by
  let W := HomologicalComplex.quasiIso T.Modules (up ℤ)
  let Q := (DerivedCategory.Q : CochainComplex T.Modules ℤ ⥤ DerivedCategory T.Modules)
  let F := Localization.Construction.lift Q (Localization.inverts Q W)
  let e : W.Q ⋙ F ≅ Q := eqToIso (Localization.Construction.fac Q
    (Localization.inverts Q W))
  change e.inv.app A ≫ F.map (W.Q.map a) ≫ e.hom.app B = Q.map a
  calc
    e.inv.app A ≫ F.map (W.Q.map a) ≫ e.hom.app B =
        e.inv.app A ≫ (F.map (W.Q.map a) ≫ e.hom.app B) := rfl
    _ = e.inv.app A ≫ (e.hom.app A ≫ Q.map a) :=
      congrArg (fun t ↦ e.inv.app A ≫ t) (e.hom.naturality a)
    _ = Q.map a := by simp

/-- The specified backward leg, transported from the native formal path localization. -/
noncomputable def localizedRoofInverse {T : RingedSpace.{u}}
    {A B : CochainComplex T.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    DerivedCategory.Q.obj B ⟶ DerivedCategory.Q.obj A := (localizedRoofIso a ha).inv

/-- Cancellation for the specified forward and backward legs. -/
@[reassoc (attr := simp)]
theorem localizedRoofInverse_hom_inv {T : RingedSpace.{u}}
    {A B : CochainComplex T.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    DerivedCategory.Q.map a ≫ localizedRoofInverse a ha = 𝟙 _ := by
  rw [← localizedRoofIso_hom a ha]
  exact (localizedRoofIso a ha).hom_inv_id

/-- Cancellation in the other order. -/
@[reassoc (attr := simp)]
theorem localizedRoofInverse_inv_hom {T : RingedSpace.{u}}
    {A B : CochainComplex T.Modules ℤ} (a : A ⟶ B) (ha : QuasiIso a) :
    localizedRoofInverse a ha ≫ DerivedCategory.Q.map a = 𝟙 _ := by
  rw [← localizedRoofIso_hom a ha]
  exact (localizedRoofIso a ha).inv_hom_id

end modulePullbackDerived

end

end AlgebraicGeometry.RingedSpace
