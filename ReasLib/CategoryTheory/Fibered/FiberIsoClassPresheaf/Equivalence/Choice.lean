/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Equivalence.QuasiInverse

/-!
# Fiber-class presheaves from an equivalence property

This leaf specializes the explicit quasi-inverse comparison to the canonical
choice attached to `BasedFunctor.IsEquivalence`. The choice remains visible in
the inverse computation API, while the forward map depends only on the given
based functor.
-/

@[expose] public section

universe u v uX vX vY

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor.IsEquivalence

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uX} C}

end BasedFunctor.IsEquivalence

end CategoryTheory
