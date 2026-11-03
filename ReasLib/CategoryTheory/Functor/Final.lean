/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Finality from connected strict fibers

Connected strict fibers together with lifts of base morphisms imply finality.  The conclusion is
the canonical `Functor.Final` owner and therefore feeds directly into the standard colimit API.
-/

@[expose] public section

universe vI uI vJ uJ

namespace CategoryTheory.Functor

variable {I : Type uI} [Category.{vI} I]
variable {J : Type uJ} [Category.{vJ} J]

end CategoryTheory.Functor
