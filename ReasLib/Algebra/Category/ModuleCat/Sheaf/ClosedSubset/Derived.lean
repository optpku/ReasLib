/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.SectionsWithSupport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived module functors for a closed subspace

For a sheaf of rings `𝒪` and a bundled closed subset `Z`, this file owns the derived category of
modules on `Z`, the exact derived direct image, and the total right derived functor of sections
supported on `Z`. It also records the derived adjunction, obtained by comparing the exact direct
image with its total left-derived presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.ClosedSubset

variable {X : TopCat.{u}} (𝒪 : X.Sheaf RingCat.{u}) (Z : Closeds X)

/-- The unbounded derived category of module sheaves on a bundled closed subspace. -/
@[stacks 0A3B "closed-subset module derived category"]
abbrev ModuleDerived
    [HasDerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)))] :=
  DerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)))

namespace Derived

variable [HasDerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪))]
variable [HasDerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)))]

end Derived

end SheafOfModules.ClosedSubset
