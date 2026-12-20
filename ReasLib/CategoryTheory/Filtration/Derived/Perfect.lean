/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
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
open scoped ZeroObject

universe u

namespace CategoryTheory.FilteredObject.FiniteDerived.Quotient

variable {Λ : Type u} [Ring Λ]
variable [CategoryWithHomology (GradedObject ℤ (ModuleCat.{u} Λ))]

/-- The image of a cochain complex of finite filtered modules in `DF(ModuleCat Λ)`. -/
noncomputable abbrev ofCochainComplex
    (L : CochainComplex (FilteredObject.Finite (ModuleCat.{u} Λ) ℤᵒᵖ) ℤ) :
    Category (ModuleCat.{u} Λ) :=
  (functor (ModuleCat.{u} Λ)).obj
    ((HomotopyCategory.quotient (FilteredObject.Finite (ModuleCat.{u} Λ) ℤᵒᵖ) (up ℤ)).obj L)

end CategoryTheory.FilteredObject.FiniteDerived.Quotient

namespace CategoryTheory.FilteredObject.FiniteDerived

variable {Λ : Type u} [Ring Λ]
variable [CategoryWithHomology (GradedObject ℤ (ModuleCat.{u} Λ))]

/-- An object of `DF(ModuleCat Λ)` is perfect if it is isomorphic to the image of a
bounded cochain complex of filtered finite projective objects of `FilteredObject.Finite (ModuleCat Λ) ℤᵒᵖ`. -/
def IsPerfect (K : Quotient.Category (ModuleCat.{u} Λ)) : Prop :=
  ∃ (L : CochainComplex (FilteredObject.Finite (ModuleCat.{u} Λ) ℤᵒᵖ) ℤ)
    (_ : K ≅ Quotient.ofCochainComplex L),
    CochainComplex.IsBoundedFilteredFiniteProjective L

namespace IsPerfect

variable [HasDerivedCategory (GradedObject ℤ (ModuleCat.{u} Λ))]

end IsPerfect

end CategoryTheory.FilteredObject.FiniteDerived

namespace CategoryTheory.HomotopyCategory.FilteredPerfect

variable {Λ : Type u} [Ring Λ]
variable [CategoryWithHomology (GradedObject ℤ (ModuleCat.{u} Λ))]

end CategoryTheory.HomotopyCategory.FilteredPerfect
