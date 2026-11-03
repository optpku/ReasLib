/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Explicit

/-!
# Chosen cartesian Yoneda equivalence

This leaf specializes the explicit-cleavage cartesian Yoneda API to the cleavage selected by a
fibredness instance.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor
open Functor.Fiber

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CartesianBasedFunctor.Yoneda

namespace Chosen

namespace functor

end functor

end Chosen

end CartesianBasedFunctor.Yoneda

end CategoryTheory
