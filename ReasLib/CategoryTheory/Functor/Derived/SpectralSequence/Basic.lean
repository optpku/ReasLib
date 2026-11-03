/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization.Abutment
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Right-Derived Spectral-Sequence Realizations

This file specializes the neutral filtered realization with a functorial abutment to bounded-
below total right-derived functors.  The filtered complex, spectral sequence, association, and
abutment comparison remain owned by the neutral realization API.
-/

@[expose] public section

open CategoryTheory
noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]

/-- The cohomological abutment of the bounded-below total right-derived value of `T` at `K`,
computed with the localization model `Q`. -/
@[stacks 015X "derived-functor spectral-sequence abutment"]
noncomputable abbrev abutment
    (T : A ⥤ B) [T.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) (n : ℤ) : B :=
  Functor.RightDerived.Bounded.cohomology T Q K n

/-- The degree-`n` derived abutment as a functor of the bounded-below complex. -/
@[stacks 015X "functorial derived-functor spectral-sequence abutment"]
noncomputable abbrev abutmentFunctor
    (T : A ⥤ B) [T.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (n : ℤ) : CochainComplex.Plus A ⥤ B :=
  Functor.RightDerived.Bounded.cohomologyFunctor T Q n

/-- The morphism of degree-`n` derived abutments induced by a cochain map. -/
@[stacks 015X "functorial derived-functor spectral-sequence abutment"]
noncomputable abbrev abutmentMap
    (T : A ⥤ B) [T.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    {K L : CochainComplex.Plus A} (f : K ⟶ L) (n : ℤ) :
    abutment T Q K n ⟶ abutment T Q L n :=
  Functor.RightDerived.Bounded.cohomologyMap T Q f n

namespace Realization

variable (T : A ⥤ B) [T.Additive]
  {E : Type u₃} [Category.{v₃} E]
  (Q : HomotopyCategory.Plus A ⥤ E)
  [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
  [T.toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso A)]

end Realization

end CategoryTheory.Functor.RightDerived.SpectralSequence
