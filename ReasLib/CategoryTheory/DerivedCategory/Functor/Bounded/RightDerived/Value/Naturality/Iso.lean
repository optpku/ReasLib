/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Value.Naturality

/-!
# Natural Isomorphisms of Bounded-Below Right-Derived Values

An isomorphism between functors on the bounded-below homotopy category induces a natural
isomorphism between their value functors for a fixed localization model.  The construction is
kept separate from comparisons between different localization models.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

/-- An isomorphism on the bounded-below homotopy category induces an isomorphism of value
functors computed with a fixed localization model `Q`. -/
@[stacks 015H "natural isomorphism of bounded-below total right-derived values"]
noncomputable abbrev valueNatIso
    {G H : HomotopyCategory.Plus A ⥤ D}
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    [G.HasRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    [H.HasRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    (e : G ≅ H) : valueFunctor G Q ≅ valueFunctor H Q :=
  Functor.isoWhiskerLeft (HomotopyCategory.Plus.quotient A ⋙ Q)
    (Functor.RightDerived.mapNatIso Q (HomotopyCategory.Plus.quasiIso A) e)

namespace valueNatIso

end valueNatIso

end CategoryTheory.Functor.RightDerived.Bounded
