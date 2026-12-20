/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit.Comparison

/-!
# Representatives in the abstract left-fraction Hom-colimit

The concrete `ColimitType` model already has canonical representatives of left fractions. This
file exposes the corresponding coprojections in mathlib's chosen colimit and computes both
directions of the localization comparison on them.
-/

@[expose] public section

universe v u vD uD

namespace CategoryTheory.MorphismProperty.LeftFraction.Localization

open Limits Opposite

variable {C : Type u} [Category.{v} C]

/-- The canonical representative of a left fraction in mathlib's chosen target-denominator
Hom-colimit. -/
noncomputable def fractionToColimit (W : MorphismProperty C) (X Y : C)
    (z : W.LeftFraction X Y) :
    (colimit (homDiagram W X Y) : Type (max u v)) :=
  colimit.ι (homDiagram W X Y) (Under.mk ⊤ z.s z.hs)
    (ULift.up (eqToHom (Opposite.unop_op X).symm ≫ z.f))

variable {D : Type uD} [Category.{vD} D]

end CategoryTheory.MorphismProperty.LeftFraction.Localization
