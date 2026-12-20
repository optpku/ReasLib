/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.IdealPower.Predicate
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Ideal-power-torsion modules

The modules whose elements are annihilated by powers of a fixed ideal form an abelian full
subcategory. The primary-component construction is a coreflector onto this subcategory, and its
inclusion into the ambient module category is exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {A : Type u} [CommRing A]

namespace IdealPowerTorsion

/-- The full subcategory of `A`-modules that are power torsion for `I`. -/
abbrev category (I : Ideal A) :=
  ObjectProperty.FullSubcategory
    ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
      ObjectProperty (ModuleCat.{u} A))

/-- The inclusion of ideal-power-torsion modules into all `A`-modules. -/
abbrev inclusion (I : Ideal A) : category I ⥤ ModuleCat.{u} A :=
  ObjectProperty.ι
    ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
      ObjectProperty (ModuleCat.{u} A))

end IdealPowerTorsion

end CategoryTheory.ModuleCat

end
