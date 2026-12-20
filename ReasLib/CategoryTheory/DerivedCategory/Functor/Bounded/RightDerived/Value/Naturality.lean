/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Value
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right

/-!
# Naturality of Bounded-Below Right-Derived Values

This leaf makes the bounded-below value construction functorial in the functor being derived.
It works for an arbitrary fixed localization model and is independent of cohomology or any
spectral-sequence construction.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

/-- A natural transformation between functors on the bounded-below homotopy category induces a
natural transformation between their value functors, computed with the same localization model.
-/
@[stacks 015H "naturality of bounded-below total right-derived values"]
noncomputable abbrev valueNatTrans
    {G H : HomotopyCategory.Plus A ⥤ D}
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [G.HasRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    [H.HasRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    (τ : G ⟶ H) : valueFunctor G Q ⟶ valueFunctor H Q :=
  Functor.whiskerLeft (HomotopyCategory.Plus.quotient A ⋙ Q)
    (Functor.RightDerived.mapNatTrans Q (HomotopyCategory.Plus.quasiIso A) τ)

namespace valueNatTrans

end valueNatTrans

end CategoryTheory.Functor.RightDerived.Bounded
