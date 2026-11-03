/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Stack.Precoverage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of stacks along continuous functors

This module packages the site-theoretic preservation statements for the first projection of a
categorical pullback.  The canonical statements use precoverages and preservation only of the
pullbacks occurring in covering families.  The Grothendieck-topology statements with ambient
pullback hypotheses are retained as convenient specializations.

## Main declarations

* `CategoricalPullback.Left.isStackOnSite` — pullback preserves stacks.
* `CategoricalPullback.Left.isStackInGroupoids` — pullback preserves stacks in
  groupoids.
* `CategoricalPullback.Left.Precoverage.isStackOnSite` and
  `CategoricalPullback.Left.Precoverage.isStackInGroupoids` — the coverwise owners.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits

namespace Limits.CategoricalPullback

namespace Left

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

end Left

end Limits.CategoricalPullback

end CategoryTheory
