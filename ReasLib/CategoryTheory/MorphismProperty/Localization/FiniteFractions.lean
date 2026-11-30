/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.Basic.Finite.Defs

/-!
# Common denominators for finite families of fractions

Finite families of morphisms in a localization admit fraction representatives with one common
denominator.  The statements are independent of the chosen localization model and allow the
non-denominator objects to vary with the finite index.
-/

@[expose] public section

open CategoryTheory
open MorphismProperty

universe u v uι uD vD

namespace CategoryTheory.Localization

variable {C : Type u} {D : Type uD} [Category.{v} C] [Category.{vD} D]
variable (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]

end CategoryTheory.Localization
