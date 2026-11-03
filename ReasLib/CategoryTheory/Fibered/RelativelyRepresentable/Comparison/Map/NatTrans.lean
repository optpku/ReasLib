/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Comparison.Map.Basic

/-!
# `2`-cell action of the relative-representability comparison map

This leaf sends a `2`-cell between morphisms into the canonical two-fibre product to the
corresponding natural transformation between ordinary categorical-pullback comparison functors,
and bundles the resulting local action as a functor on the hom category.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.PseudoPullbackComparison

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace mapFunctor

end mapFunctor

namespace mapIso

end mapIso

end

end FiberedCategoryOver.Groupoids.PseudoPullbackComparison

end CategoryTheory
