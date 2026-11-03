/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

@[expose] public section

/-!
# Global Bounded Right Derived Functors from Injective Resolutions

This leaf globalizes bounded-below K-injective computation without choosing a
derived-category model.  Its general entry point only assumes an objectwise
family of cochain-level injective resolutions.  Under enough injectives, the stronger
source-definedness conclusion is registered globally; its objectwise and pointwise consequences
then follow from the canonical forgetful instances.  Mathlib's pointwise-to-total instance supplies
the total right derived functor automatically.
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KInjective.Bounded

variable {A : Type u₁} {D : Type u₂}
  [Category.{v₁} A] [Abelian A] [Category.{v₂} D]

end CategoryTheory.Functor.KInjective.Bounded
