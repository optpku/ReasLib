/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Resolution
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift

/-!
# Quasi-isomorphisms of bounded finite locally free complexes

This module defines the full subcategory of the homotopy category of
$\mathcal O_X$-modules on bounded cochain complexes with finite locally free
terms. It equips this subcategory with the morphism property obtained by
restricting the ambient quasi-isomorphisms, giving the class of maps to
invert in a localization.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Localization
open CategoryTheory.ObjectProperty
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Bounded homotopy objects of `X.Modules` whose terms are finite locally free. This is
`Kᵇ(𝒜)` for the additive category `𝒜` of finite locally free `𝒪_X`-modules. -/
def boundedFiniteLocallyFreeHomotopy (X : Scheme.{u}) :
    ObjectProperty (HomotopyCategory X.Modules (up ℤ)) :=
  fun K ↦ SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree K.as

/-- The homotopy category `Kᵇ(𝒜)` of bounded complexes of finite locally free
`𝒪_X`-modules. -/
abbrev BoundedFiniteLocallyFreeHomotopy (X : Scheme.{u}) :=
  (boundedFiniteLocallyFreeHomotopy X).FullSubcategory

namespace BoundedFiniteLocallyFreeHomotopy

/-- Quasi-isomorphisms in `Kᵇ(𝒜)`, obtained by restricting homotopy-category
quasi-isomorphisms. -/
abbrev quasiIso (X : Scheme.{u}) :
    MorphismProperty (BoundedFiniteLocallyFreeHomotopy X) :=
  fullSubcategoryLocalizationSystem (boundedFiniteLocallyFreeHomotopy X)
    (HomotopyCategory.quasiIso X.Modules (up ℤ))

end BoundedFiniteLocallyFreeHomotopy

end AlgebraicGeometry.Scheme
