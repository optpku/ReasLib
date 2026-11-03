/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Finite-shape preservation by localization functors

A localization admitting a left calculus of fractions preserves finite colimits; dually, one
admitting a right calculus preserves finite limits.  The model-independent theorems use the same
argument order, and canonical localization functors receive reusable instances.
-/

@[expose] public section

open CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory

open MorphismProperty

variable {C : Type uC} [Category.{vC} C]

namespace Functor.IsLocalization

end Functor.IsLocalization

namespace MorphismProperty.LeftFraction.Localization

end MorphismProperty.LeftFraction.Localization

end CategoryTheory
