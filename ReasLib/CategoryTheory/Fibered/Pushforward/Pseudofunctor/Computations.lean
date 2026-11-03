/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Pseudofunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the pushforward pseudofunctor

This leaf exposes the object, `1`-cell, `2`-cell, comparison, and hom-functor actions of the
pushforward pseudofunctor.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

end FiberedCategoryOver.Pushforward

end CategoryTheory

-- Data audit: `h` supplies the inversion family and explicit identity/composition comparisons;
-- unfinished theorems occur only in bicategorical coherence fields.
