/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure

@[expose] public section

/-!
# Homological and Triangulated Localization Lifts

This leaf packages the structures carried by the canonical lift of a functor
through an arbitrary localization.  It is intentionally formulated for a
localization functor `L`, rather than only for a chosen quotient construction:
the same API applies to Verdier quotients, derived-category localizations, and
other exact localizations.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Localization

open Limits MorphismProperty Pretriangulated

section CommShift

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]

/-- the canonical lift of a shift-commuting functor through a
shift-commuting localization functor also commutes with shifts. -/
@[stacks 05R7]
noncomputable instance liftCommShift
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    [L.CommShift ℤ] (F : C ⥤ E) [F.CommShift ℤ] (hF : W.IsInvertedBy F) :
    (lift F hF L).CommShift ℤ :=
  Functor.commShiftOfLocalization L W ℤ F (lift F hF L)

end CommShift

section Homological

variable {C : Type u₁} {D : Type u₂} {A : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} A]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [Abelian A]

end Homological

section Triangulated

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]

end Triangulated

end CategoryTheory.Localization
