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

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Value.Naturality

/-!
# Naturality of Bounded-Below Right-Derived Cohomology

This leaf transports natural transformations of additive functors through a chosen bounded-below
right-derived model and then through target cohomology.  The core cohomology object and map owners
remain in `RightDerived.Cohomology`; this file contains only the naturality layer.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

/-- A natural transformation of additive functors induces a natural transformation between their
bounded-below right-derived cohomology functors, using the same localization model `Q`. -/
@[stacks 015H "naturality of bounded-below total right-derived cohomology",
  stacks 015X "naturality of derived-functor spectral-sequence abutments"]
noncomputable abbrev cohomologyNatTrans
    {F G : A ⥤ B} [F.Additive] [G.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    [G.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (τ : F ⟶ G) (n : ℤ) :
    cohomologyFunctor F Q n ⟶ cohomologyFunctor G Q n :=
  Functor.whiskerRight
    (valueNatTrans Q (CategoryTheory.NatTrans.toBoundedBelowDerived τ))
    (DerivedCategory.Plus.homologyFunctor B n)

end CategoryTheory.Functor.RightDerived.Bounded
