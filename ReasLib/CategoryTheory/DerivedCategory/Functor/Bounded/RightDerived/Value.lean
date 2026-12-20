/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Values of Bounded-Below Right Derived Functors

This file packages the value of a total right-derived functor on a bounded-below complex for an
arbitrary localization model. It is independent of any resolution or spectral-sequence
construction; the derived-category cohomology specialization lives in `RightDerived.Cohomology`.
The functorial owner is exposed first, so object and morphism computations use the ordinary
`Functor` API.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

/-- The bounded-below value functor obtained by composing the homotopy quotient,
the chosen localization model, and a total right-derived functor. -/
@[stacks 015H "bounded-below total right-derived value functor"]
noncomputable abbrev valueFunctor
    {D : Type u₂} [Category.{v₂} D]
    (G : HomotopyCategory.Plus A ⥤ D)
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [G.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    CochainComplex.Plus A ⥤ D :=
  HomotopyCategory.Plus.quotient A ⋙ Q ⋙
    G.totalRightDerived Q (HomotopyCategory.Plus.quasiIso A)

namespace valueFunctor

end valueFunctor

/-- The value at `K` of the total right derived functor of `G`, computed using the
bounded-below localization model `Q`. -/
@[stacks 015H "bounded-below total right-derived value"]
noncomputable abbrev value
    {D : Type u₂} [Category.{v₂} D]
    (G : HomotopyCategory.Plus A ⥤ D)
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [G.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) : D :=
  (valueFunctor G Q).obj K

/-- The morphism induced on bounded-below right-derived values by a cochain map. -/
@[stacks 015H "bounded-below total right-derived value map"]
noncomputable abbrev valueMap
    {D : Type u₂} [Category.{v₂} D]
    (G : HomotopyCategory.Plus A ⥤ D)
    {E : Type u₃} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [G.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    {K L : CochainComplex.Plus A} (f : K ⟶ L) :
    value G Q K ⟶ value G Q L :=
  (valueFunctor G Q).map f

end CategoryTheory.Functor.RightDerived.Bounded
