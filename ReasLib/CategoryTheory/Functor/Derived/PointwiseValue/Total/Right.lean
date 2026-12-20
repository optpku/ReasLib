/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Right
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Total Right-Derived Functors and Pointwise Values

This file compares the chosen total right-derived functor with its concrete pointwise colimit
values.  It exposes both arbitrary costructured-arrow legs and denominator specializations.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison between the total right-derived functor at `S.Q.obj X` and its
pointwise colimit presentation at `X`. -/
@[stacks 05SA]
noncomputable def RightDerived.Value.totalIso
    (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    [F.HasPointwiseRightDerivedFunctor S] :
    (F.totalRightDerived S.Q S).obj (S.Q.obj X) ≅ RightDerived.Value.obj F S X :=
  RightDerived.Value.modelIso F S (F.totalRightDerived S.Q S)
    (F.totalRightDerivedUnit S.Q S) X

/-- At an arbitrary localized object, the total right-derived value is canonically isomorphic
to the pointwise value at the selected source preimage. -/
@[stacks 05SA]
noncomputable def RightDerived.Value.totalIso.objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (X : S.Localization)
    [F.HasPointwiseRightDerivedFunctor S] :
    (F.totalRightDerived S.Q S).obj X ≅ RightDerived.Value.obj F S (S.Q.objPreimage X) :=
  RightDerived.Value.modelIso.objPreimage F S (F.totalRightDerived S.Q S)
    (F.totalRightDerivedUnit S.Q S) X

namespace RightDerived.Value.totalIso.objPreimage

end RightDerived.Value.totalIso.objPreimage

end CategoryTheory.Functor
