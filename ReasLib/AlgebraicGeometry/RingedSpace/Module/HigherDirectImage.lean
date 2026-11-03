/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Additive
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flasque
import Mathlib.Tactic.CrossRefAttribute

/-!
# Higher Direct Images of Modules on Ringed Spaces

This file owns the classical higher direct images of module sheaves along a morphism of ringed
spaces. The object and map API is functorial by construction; the injective-resolution
comparison provides its standard computational model.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

/-- The degree-`i` higher direct image functor on module sheaves along a morphism of ringed
spaces, using the proved generic sheaf-of-modules resolution construction. -/
abbrev higherDirectImageModuleFunctor
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (i : ℕ) : X.Modules ⥤ Y.Modules :=
  letI : HasInjectiveResolutions X.Modules :=
    SheafOfModules.LargeSite.injectiveResolutions _ X.ringCatSheaf
  letI : (pushforward f).Additive := ⟨by intros; rfl⟩
  (pushforward f).rightDerived i

/-- The degree-`i` higher direct image of a module sheaf along a morphism of ringed spaces. -/
@[stacks 0715 "ringed-space higher direct image"]
abbrev higherDirectImageModule
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (F : X.Modules) (i : ℕ) : Y.Modules :=
  (higherDirectImageModuleFunctor f i).obj F

/-- The map on higher direct images induced by a morphism of module sheaves. -/
abbrev higherDirectImageModuleMap
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) {F G : X.Modules} (a : F ⟶ G) (i : ℕ) :
    higherDirectImageModule f F i ⟶ higherDirectImageModule f G i :=
  (higherDirectImageModuleFunctor f i).map a

namespace HigherDirectImage

/-- A chosen injective resolution computes the higher direct image through the homology of its
pushforward. -/
@[stacks 0715 "injective-resolution computation"]
noncomputable abbrev isoHomologyPushforward
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    (F : X.Modules) (I : InjectiveResolution F) (i : ℕ) :
    letI : (pushforward f).Additive := ⟨by intros; rfl⟩
    higherDirectImageModule f F i ≅
      (HomologicalComplex.homologyFunctor Y.Modules (ComplexShape.up ℕ) i).obj
        (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) :=
  letI : HasInjectiveResolutions X.Modules :=
    SheafOfModules.LargeSite.injectiveResolutions _ X.ringCatSheaf
  letI : (pushforward f).Additive := ⟨by intros; rfl⟩
  I.isoRightDerivedObj (pushforward f) i

end HigherDirectImage

end AlgebraicGeometry.RingedSpace.Hom
