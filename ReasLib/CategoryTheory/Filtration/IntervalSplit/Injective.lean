/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Injective
public import ReasLib.CategoryTheory.Filtration.IntervalSplit.Computation
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered-Injective Interval Presentations

This module records the filtered-injective structure of the canonical interval-split model and
the classification of finite filtered-injective objects by such models.
-/

@[expose] public section

open CategoryTheory

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.IntervalSplit

variable {C : Type u} [Category.{v} C] [Abelian C]

-- Local instance justification (instance diamond): Mathlib intentionally keeps this canonical
-- Abelian construction local because registering it globally interferes with unrelated
-- finite-(co)product instance search.
attribute [local instance] Abelian.hasFiniteBiproducts

namespace FilteredInjective

end FilteredInjective

namespace InjectivePresentation

end InjectivePresentation

namespace HasInjectivePresentation

end HasInjectivePresentation

namespace FilteredInjective

end FilteredInjective

namespace InjectivePresentation

end InjectivePresentation

end CategoryTheory.DecreasingFilteredObject.IntervalSplit
