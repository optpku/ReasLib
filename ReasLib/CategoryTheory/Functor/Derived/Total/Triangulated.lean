/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Domain
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Left
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total.Right
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangulated Total Derived Functors

When a triangulated functor has a source-defined derived value at every object, its pointwise
values assemble into the canonical total derived functor. This leaf equips that total functor
with the shift and distinguished-triangle API expected by triangulated applications.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Limits MorphismProperty Pretriangulated

variable {D : Type u₁} {D' : Type u₂} {E : Type u₃}
  [Category.{v₁} D] [Category.{v₂} D'] [Category.{v₃} E]
  (F : D ⥤ D') (S : MorphismProperty D) (L : D ⥤ E)

section Right

variable [HasShift D ℤ] [HasShift D' ℤ] [HasShift E ℤ]

/-- The extension unit exhibiting the source-shifted total right-derived functor as the
right-derived model of `shiftFunctor D n ⋙ F`. -/
@[stacks 05SE "total right-derived source-shift unit"]
noncomputable def totalRightDerivedShiftUnit (n : ℤ)
    [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    shiftFunctor D n ⋙ F ⟶
      L ⋙ (shiftFunctor E n ⋙ F.totalRightDerived L S) :=
  (whiskerLeft (shiftFunctor D n) (F.totalRightDerivedUnit L S) ≫
    (associator _ _ _).inv) ≫
    whiskerRight (L.commShiftIso n).hom (F.totalRightDerived L S) ≫
    (associator _ _ _).hom

/-- The canonical shift comparison on the total right-derived functor.  Its first factor is
the uniqueness isomorphism for the source-shifted pointwise Kan extension; its second factor
identifies postcomposition by a shift with the Kan extension of the shifted target functor. -/
@[stacks 05SE "total right-derived shift comparison"]
noncomputable def totalRightDerivedShiftIso (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    shiftFunctor E n ⋙ F.totalRightDerived L S ≅
      F.totalRightDerived L S ⋙ shiftFunctor D' n :=
  (@leftKanExtensionUniqueOfIso _ _ _ _ _ _
      (shiftFunctor E n ⋙ F.totalRightDerived L S)
      (L := L) (F := shiftFunctor D n ⋙ F)
      (totalRightDerivedShiftUnit F S L n)
      (((isLeftKanExtension_iff_postcomp₁
          (shiftFunctor E n) (L.commShiftIso n).symm
          (whiskerLeft (shiftFunctor D n) (F.totalRightDerivedUnit L S) ≫
            (associator _ _ _).inv)).mp
        ((isLeftKanExtension_iff_precomp
          (F.totalRightDerived L S) (shiftFunctor D n)
          (F.totalRightDerivedUnit L S)).mp
            ((isRightDerivedFunctor_iff_isLeftKanExtension
              (RF := F.totalRightDerived L S)
              (α := F.totalRightDerivedUnit L S) S).mp inferInstance))))
      (G := F ⋙ shiftFunctor D' n) (F.commShiftIso n)
      (F.totalRightDerived L S ⋙ shiftFunctor D' n)
      (whiskerRight (F.totalRightDerivedUnit L S) (shiftFunctor D' n) ≫
        (associator _ _ _).hom)
      (LeftExtension.isPointwiseLeftKanExtensionEquivOfIso
        (LeftExtension.postcompose₂ObjMkIso (shiftFunctor D' n)
          (F.totalRightDerivedUnit L S))
        ((isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
          (F' := F.totalRightDerived L S) (F := F) (L := L)
          (α := F.totalRightDerivedUnit L S) (W := S)).postcompose
            (shiftFunctor D' n))).isLeftKanExtension)

end Right

section Left

variable [HasShift D ℤ] [HasShift D' ℤ] [HasShift E ℤ]

/-- The extension counit exhibiting the source-shifted total left-derived functor as the
left-derived model of `shiftFunctor D n ⋙ F`. -/
@[stacks 05SE "total left-derived source-shift counit"]
noncomputable def totalLeftDerivedShiftCounit (n : ℤ)
    [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    L ⋙ (shiftFunctor E n ⋙ F.totalLeftDerived L S) ⟶
      shiftFunctor D n ⋙ F :=
  (associator _ _ _).inv ≫
    whiskerRight (L.commShiftIso n).inv (F.totalLeftDerived L S) ≫
    ((associator _ _ _).hom ≫
      whiskerLeft (shiftFunctor D n) (F.totalLeftDerivedCounit L S))

/-- The canonical shift comparison on the total left-derived functor.  It compares the
source-shifted pointwise Kan extension with the target-shifted one through
`F.commShiftIso`. -/
@[stacks 05SE "total left-derived shift comparison"]
noncomputable def totalLeftDerivedShiftIso (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    shiftFunctor E n ⋙ F.totalLeftDerived L S ≅
      F.totalLeftDerived L S ⋙ shiftFunctor D' n :=
  @rightKanExtensionUniqueOfIso _ _ _ _ _ _
      (shiftFunctor E n ⋙ F.totalLeftDerived L S)
      (L := L) (F := shiftFunctor D n ⋙ F)
      (totalLeftDerivedShiftCounit F S L n)
      (((isRightKanExtension_iff_postcomp₁
          (shiftFunctor E n) (L.commShiftIso n).symm
          ((associator _ _ _).hom ≫
            whiskerLeft (shiftFunctor D n) (F.totalLeftDerivedCounit L S))).mp
        ((isRightKanExtension_iff_precomp
          (F.totalLeftDerived L S) (shiftFunctor D n)
          (F.totalLeftDerivedCounit L S)).mp
            ((isLeftDerivedFunctor_iff_isRightKanExtension
              (LF := F.totalLeftDerived L S)
              (α := F.totalLeftDerivedCounit L S) S).mp inferInstance))))
      (G := F ⋙ shiftFunctor D' n) (F.commShiftIso n)
      (F.totalLeftDerived L S ⋙ shiftFunctor D' n)
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n))
      (RightExtension.isPointwiseRightKanExtensionEquivOfIso
        (RightExtension.postcompose₂ObjMkIso (shiftFunctor D' n)
          (F.totalLeftDerivedCounit L S))
        ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
          (F' := F.totalLeftDerived L S) (F := F) (L := L)
          (α := F.totalLeftDerivedCounit L S) (W := S)).postcompose
            (shiftFunctor D' n))).isRightKanExtension

end Left

end CategoryTheory.Functor
