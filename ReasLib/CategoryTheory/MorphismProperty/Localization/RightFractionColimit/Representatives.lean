/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Localization.HomEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFractionColimit.Basic

/-!
# Representatives in the abstract right-fraction Hom-colimit

This file lifts the canonical `ColimitType` representative of a right fraction to mathlib's
chosen source-denominator colimit and records both directions of the localization comparison.
-/

@[expose] public section

universe v u vD uD

namespace CategoryTheory.MorphismProperty.RightFraction.Localization

open Limits Opposite

variable {C : Type u} [Category.{v} C]

/-- The canonical representative of a right fraction in mathlib's chosen source-denominator
Hom-colimit. -/
noncomputable def fractionToColimit (W : MorphismProperty C)
    [W.HasRightCalculusOfFractions] (X Y : C) (z : W.RightFraction X Y) :
    (colimit (homDiagram W X Y) : Type (max u v)) :=
  colimit.ι (homDiagram W X Y)
    (Opposite.op (Over.mk (⊤ : MorphismProperty C) z.s z.hs)) (ULift.up z.f)

variable {D : Type uD} [Category.{vD} D]

end CategoryTheory.MorphismProperty.RightFraction.Localization
