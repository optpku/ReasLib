/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Right-Derived Models and Pointwise Values

This file compares an arbitrary right-derived model with the concrete pointwise colimit value.
The chosen total right-derived functor is only one specialization of this construction.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison from any right-derived model to the pointwise colimit value. -/
@[stacks 05SA "right-derived model comparison with pointwise values"]
noncomputable def RightDerived.Value.modelIso
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) (X : C) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] :
    RF.obj (S.Q.obj X) ≅ RightDerived.Value.obj F S X :=
  ((isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
      (F' := RF) (F := F) (L := S.Q) (α := α) (W := S)) (S.Q.obj X)).isoColimit

namespace RightDerived.Value.modelIso

/-- At a localized object, a right-derived model is canonically compared with the pointwise
value at the selected source preimage. -/
@[stacks 05SA "right-derived model comparison at a localization object"]
noncomputable def objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) (X : S.Localization) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] :
    RF.obj X ≅ RightDerived.Value.obj F S (S.Q.objPreimage X) :=
  RF.mapIso (S.Q.objObjPreimageIso X).symm ≪≫
    RightDerived.Value.modelIso F S RF α (S.Q.objPreimage X)

namespace objPreimage

end objPreimage

end RightDerived.Value.modelIso

end CategoryTheory.Functor
