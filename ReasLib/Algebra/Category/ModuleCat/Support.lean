/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Module.SectionsWithSupport
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

/-!
# Modules supported on a subset of the prime spectrum

For a commutative ring `A` and a subset `T` of `PrimeSpectrum A`, `supportedOn T`
is the object property on `ModuleCat A` requiring the support of a module to be
contained in `T`. Equivalently, the module localizes to zero at every prime outside `T`.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.ModuleCat

variable {A : Type u} [CommRing A]

/-- The object property of `A`-modules whose support is contained in `T`. -/
def supportedOn (T : Set (PrimeSpectrum A)) :
    ObjectProperty (ModuleCat.{v} A) :=
  fun M ↦ Module.support A M ⊆ T

end CategoryTheory.ModuleCat
