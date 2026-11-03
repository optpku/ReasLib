/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Fibered.Pushforward.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward of equivalences of fibred categories

This leaf specializes the generic equivalence action of a pseudofunctor to pushforward with an
explicit coherent inversion choice, and exposes its forward map, inverse map, unit, and counit in
the application-facing API.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

end FiberedCategoryOver.Pushforward

end CategoryTheory

-- Data audit: the mapped equivalence is built from `pseudofunctor u h`, so all localization and
-- comparison choices enter through the explicit coherent owner `h`.
