/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.Algebra.Homology.HomotopyCategory.FilteredPerfect
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
public import ReasLib.CategoryTheory.Filtration.Derived.Forget

/-!
# Perfect objects in the finite filtered derived category

Filtered-perfect derived objects have bounded filtered finite-projective
representatives. Their underlying and associated-graded derived objects are perfect.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open scoped DecreasingFilteredObject.Finite ZeroObject

universe u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient

variable {Λ : Type u} [Ring Λ]
variable [CategoryWithHomology (GradedObject ℤ (ModuleCat.{u} Λ))]

/-- The image of a cochain complex of finite filtered modules in `DF(ModuleCat Λ)`. -/
noncomputable abbrev ofCochainComplex
    (L : CochainComplex (Filᶠ(ModuleCat.{u} Λ)) ℤ) :
    Category (ModuleCat.{u} Λ) :=
  (functor (ModuleCat.{u} Λ)).obj
    ((HomotopyCategory.quotient (Filᶠ(ModuleCat.{u} Λ)) (up ℤ)).obj L)

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable {Λ : Type u} [Ring Λ]
variable [CategoryWithHomology (GradedObject ℤ (ModuleCat.{u} Λ))]

/-- An object of `DF(ModuleCat Λ)` is perfect if it is isomorphic to the image of a
bounded cochain complex of filtered finite projective objects of `Filᶠ(ModuleCat Λ)`. -/
def IsPerfect (K : Quotient.Category (ModuleCat.{u} Λ)) : Prop :=
  ∃ (L : CochainComplex (Filᶠ(ModuleCat.{u} Λ)) ℤ)
    (_ : K ≅ Quotient.ofCochainComplex L),
    CochainComplex.IsBoundedFilteredFiniteProjective L

namespace IsPerfect

variable [HasDerivedCategory (GradedObject ℤ (ModuleCat.{u} Λ))]

end IsPerfect

end CategoryTheory.DecreasingFilteredObject.FiniteDerived

namespace CategoryTheory.HomotopyCategory.FilteredPerfect

variable {Λ : Type u} [Ring Λ]
variable [CategoryWithHomology (GradedObject ℤ (ModuleCat.{u} Λ))]

end CategoryTheory.HomotopyCategory.FilteredPerfect
