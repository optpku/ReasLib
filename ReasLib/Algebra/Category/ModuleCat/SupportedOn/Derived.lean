/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Module.SectionsWithSupport
public import ReasLib.Algebra.Category.ModuleCat.Support
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

@[expose] public section

/-!
# Derived sections with support

The submodule of sections supported on a subset of a prime spectrum defines a
coreflector onto the category of supported modules. Its K-injective total
right-derived functor is the functor denoted `RH⁰_T` in the Stacks Project.
-/

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The full subcategory of `A`-modules whose support is contained in `T`. -/
abbrev category (T : Set (PrimeSpectrum A)) :=
  (ModuleCat.supportedOn T : ObjectProperty (ModuleCat.{u} A)).FullSubcategory

/-- The inclusion of modules supported on `T` into all `A`-modules. -/
abbrev inclusion (T : Set (PrimeSpectrum A)) : category T ⥤ ModuleCat.{u} A :=
  (ModuleCat.supportedOn T : ObjectProperty (ModuleCat.{u} A)).ι

end CategoryTheory.ModuleCat.SupportedOn
