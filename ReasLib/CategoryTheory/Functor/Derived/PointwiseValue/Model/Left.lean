/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Left-Derived Models and Pointwise Values

This file compares an arbitrary left-derived model with the concrete pointwise limit value.
The chosen total left-derived functor is only one specialization of this construction.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison from any left-derived model to the pointwise limit value. -/
@[stacks 05SA "left-derived model comparison with pointwise values"]
noncomputable def LeftDerived.Value.modelIso
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) (X : C) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] :
    LF.obj (S.Q.obj X) ≅ LeftDerived.Value.obj F S X :=
  ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
      (F' := LF) (F := F) (L := S.Q) (α := α) (W := S)) (S.Q.obj X)).isoLimit

namespace LeftDerived.Value.modelIso

/-- At a localized object, a left-derived model is canonically compared with the pointwise
value at the selected source preimage. -/
@[stacks 05SA "left-derived model comparison at a localization object"]
noncomputable def objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) (X : S.Localization) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] :
    LF.obj X ≅ LeftDerived.Value.obj F S (S.Q.objPreimage X) :=
  LF.mapIso (S.Q.objObjPreimageIso X).symm ≪≫
    LeftDerived.Value.modelIso F S LF α (S.Q.objPreimage X)

namespace objPreimage

end objPreimage

end LeftDerived.Value.modelIso

end CategoryTheory.Functor
