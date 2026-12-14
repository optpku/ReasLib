/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import ReasLib.CategoryTheory.Filtration.FiniteInjective
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.FullSubcategory
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Target
public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered-Injective Models for Finite Filtered Derived Categories

The functor in this file has the actual bounded-below homotopy category of
finite filtered-injective objects as its source.  It is a composite through
the finite filtered homotopy category and its canonical bounded localization;
it does not choose a derived-category presentation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u vD uD

namespace CategoryTheory

namespace DecreasingFilteredObject

namespace FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.FilteredInjective

section Resolutions

variable {C}

end Resolutions

section Comparison

variable {A : Type u} [_root_.CategoryTheory.Category.{v} A] [Abelian A]
variable [HasDerivedCategory (GradedObject ℤ A)]
variable {D : Type uD} [_root_.CategoryTheory.Category.{vD} D]

namespace RightDerived

section Computation

variable (source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ D)
variable (onFilteredInjectives : HomotopyCategory.Plus (Finite.FilteredInjective.category A) ⥤ D)

end Computation

namespace isoOfEnoughInjectives

variable [EnoughInjectives A]
variable {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ D}
variable {onFilteredInjectives :
  HomotopyCategory.Plus (Finite.FilteredInjective.category A) ⥤ D}

end isoOfEnoughInjectives
end RightDerived

end Comparison

end Plus.FilteredInjective

end FiniteDerived

end DecreasingFilteredObject

end CategoryTheory
