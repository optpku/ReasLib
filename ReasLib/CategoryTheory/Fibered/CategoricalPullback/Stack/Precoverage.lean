/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.CategoryTheory.Sites.Descent.Precoverage
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of stacks on precoverage-presented sites

The first projection of a categorical pullback preserves stacks under coverwise continuity.
Only pullbacks along arrows in the selected covering families are required and preserved.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits

namespace Limits.CategoricalPullback.Left.Precoverage

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Limits.CategoricalPullback.Left.Precoverage

end CategoryTheory
