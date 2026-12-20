/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Left
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Total Left-Derived Functors and Pointwise Values

This file compares the chosen total left-derived functor with its concrete pointwise limit
values.  It exposes both arbitrary structured-arrow legs and denominator specializations.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison between the total left-derived functor at `S.Q.obj X` and its
pointwise limit presentation at `X`. -/
@[stacks 05SA]
noncomputable def LeftDerived.Value.totalIso
    (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    [F.HasPointwiseLeftDerivedFunctor S] :
    (F.totalLeftDerived S.Q S).obj (S.Q.obj X) ≅ LeftDerived.Value.obj F S X :=
  LeftDerived.Value.modelIso F S (F.totalLeftDerived S.Q S)
    (F.totalLeftDerivedCounit S.Q S) X

/-- At an arbitrary localized object, the total left-derived value is canonically isomorphic
to the pointwise value at the selected source preimage. -/
@[stacks 05SA]
noncomputable def LeftDerived.Value.totalIso.objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (X : S.Localization)
    [F.HasPointwiseLeftDerivedFunctor S] :
    (F.totalLeftDerived S.Q S).obj X ≅ LeftDerived.Value.obj F S (S.Q.objPreimage X) :=
  LeftDerived.Value.modelIso.objPreimage F S (F.totalLeftDerived S.Q S)
    (F.totalLeftDerivedCounit S.Q S) X

namespace LeftDerived.Value.totalIso.objPreimage

end LeftDerived.Value.totalIso.objPreimage

end CategoryTheory.Functor
