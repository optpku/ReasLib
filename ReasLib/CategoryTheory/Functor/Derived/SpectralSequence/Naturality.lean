/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.SpectralSequence.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology.Naturality

/-!
# Naturality of Right-Derived Spectral-Sequence Abutments

This leaf exposes the naturality of the right-derived cohomology owner through the
application-facing abutment API.  It introduces no new realization data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

/-- A natural transformation of additive functors induces a natural transformation of their
degreewise right-derived spectral-sequence abutments. -/
@[stacks 015X "naturality of derived-functor spectral-sequence abutments"]
noncomputable abbrev abutmentNatTrans
    {T U : A ⥤ B} [T.Additive] [U.Additive]
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    [U.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (τ : T ⟶ U) (n : ℤ) :
    abutmentFunctor T Q n ⟶ abutmentFunctor U Q n :=
  Functor.RightDerived.Bounded.cohomologyNatTrans Q τ n

namespace abutmentNatTrans

end abutmentNatTrans

end CategoryTheory.Functor.RightDerived.SpectralSequence
