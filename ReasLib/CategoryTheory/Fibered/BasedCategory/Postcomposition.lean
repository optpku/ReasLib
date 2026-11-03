/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic

/-!
# Heterogeneous postcomposition over a base

This module provides universe-polymorphic postcomposition on hom-categories of
strict functors over a fixed base. It is the right-action counterpart to
`BasedCategory.Precomposition`: the source based category is explicit because
it cannot be recovered from the postcomposed based functor.
-/

@[expose] public section

universe v u vX uX vY uY vZ uZ vW uW

namespace CategoryTheory

open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace BasedCategory

end BasedCategory

end CategoryTheory
