/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat

/-!
# Derived categories of modules

This leaf supplies the standard derived-category model for module categories
over arbitrary rings.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uA w

namespace ModuleCat

/-- The standard derived-category structure on `ModuleCat A`, used to pass from cochain
complexes of `A`-modules to `DerivedCategory (ModuleCat A)`. -/
instance hasDerivedCategory (A : Type uA) [Ring A] :
    HasDerivedCategory.{max (w + 1) uA} (ModuleCat.{w} A) :=
  HasDerivedCategory.standard (ModuleCat.{w} A)

/-- The homotopy category of cochain complexes of modules in the universe
of the coefficient ring. -/
abbrev alignedHomotopyCategory (A : Type uA) [CommRing A] :=
  HomotopyCategory (ModuleCat.{uA} A) (ComplexShape.up ℤ)

/-- The derived category of modules in the universe of the coefficient ring.
The aligned choice is used for relative diagrams and tensor products. -/
abbrev alignedDerivedCategory (A : Type uA) [CommRing A] :=
  DerivedCategory (ModuleCat.{uA} A)

end ModuleCat
