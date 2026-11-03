/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
public import ReasLib.CategoryTheory.Fibered.Stack.Prestack
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable slice stacks

This leaf owns the site-theoretic criterion for the canonical slice projection.  It is separate
from the chapter entries so localization arguments can use the criterion without importing a
chapter proof file.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Over

namespace representableStack

namespace stack

end stack

end representableStack

end Over

end CategoryTheory
