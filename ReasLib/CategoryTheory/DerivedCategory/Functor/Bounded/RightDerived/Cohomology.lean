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

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Value
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Cohomology of Bounded-Below Right Derived Values

This leaf specializes `Functor.RightDerived.Bounded.valueFunctor` to a functor induced by an
additive functor between abelian categories, then takes a cohomology object in the target derived
category.  The functorial owner is exposed before the object and arrow abbreviations, so filtered
and spectral-sequence applications can use ordinary `Functor` APIs without rebuilding maps.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

/-- The degree-`n` cohomology functor of the total bounded-below right-derived value of `F`,
computed using the localization model `Q`. -/
@[stacks 015H "bounded-below total right-derived cohomology functor",
  stacks 015X "functorial derived-functor spectral-sequence abutment"]
noncomputable abbrev cohomologyFunctor
    (F : A ⥤ B) [F.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (n : ℤ) : CochainComplex.Plus A ⥤ B :=
  valueFunctor F.toBoundedBelowDerived Q ⋙
    DerivedCategory.Plus.homologyFunctor B n

/-- The degree-`n` cohomology object of the total bounded-below right-derived value of `F` at
`K`, computed using the localization model `Q`. -/
@[stacks 015H "bounded-below total right-derived cohomology",
  stacks 015X "derived-functor spectral-sequence abutment"]
noncomputable abbrev cohomology
    (F : A ⥤ B) [F.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) (n : ℤ) : B :=
  (cohomologyFunctor F Q n).obj K

/-- The map on bounded-below right-derived cohomology induced by a cochain map. -/
@[stacks 015H "bounded-below total right-derived cohomology map",
  stacks 015X "functorial derived-functor spectral-sequence abutment"]
noncomputable abbrev cohomologyMap
    (F : A ⥤ B) [F.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    {K L : CochainComplex.Plus A} (f : K ⟶ L) (n : ℤ) :
    cohomology F Q K n ⟶ cohomology F Q L n :=
  (cohomologyFunctor F Q n).map f

end CategoryTheory.Functor.RightDerived.Bounded
