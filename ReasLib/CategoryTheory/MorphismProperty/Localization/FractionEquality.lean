/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.Data.List.TFAE

/-!
# Equality criteria for fractions with a fixed denominator

For an arbitrary localization model, equality of two fractions with a common denominator can be
tested either by an admissible refinement or by an arbitrary refinement whose composite with the
denominator is admissible. The left- and right-fraction statements are kept together as dual
facades over mathlib's canonical fraction types.
-/

@[expose] public section

universe v u vD uD

namespace CategoryTheory
namespace MorphismProperty

namespace LeftFraction

variable {C : Type u} {D : Type uD} [Category.{v} C] [Category.{vD} D]
variable (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] [W.HasLeftCalculusOfFractions]
variable {X Y Y' : C}

/- Proof strategy: cancel the common mapped denominator and apply
`MorphismProperty.map_eq_iff_postcomp L W`; multiplicativity gives the second-to-third
implication, while `LeftFraction.map_eq_iff` supplies the converse. -/

end LeftFraction

namespace RightFraction

variable {C : Type u} {D : Type uD} [Category.{v} C] [Category.{vD} D]
variable (L : C ⥤ D) (S : MorphismProperty C)
  [L.IsLocalization S] [S.HasRightCalculusOfFractions]
variable {X X' Y : C}

/- Proof strategy: cancel the common mapped denominator and apply
`MorphismProperty.map_eq_iff_precomp L S`; multiplicativity gives the second-to-third
implication, while `RightFraction.map_eq_iff` supplies the converse. -/

end RightFraction

end MorphismProperty
end CategoryTheory
