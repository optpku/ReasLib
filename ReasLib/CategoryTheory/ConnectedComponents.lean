/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected-component quotient API

This file exposes the kernel and representative API for the quotient of a category by zigzag
connectedness. These statements belong to connected components themselves, independently of any
filteredness or bicategorical application.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ConnectedComponents

variable {J : Type u} [Category.{v} J]

/-- The canonical projection of a category to the discrete category of its connected
components. -/
@[stacks 04SC "connected-component quotient functor"]
def quotient (J : Type u) [Category.{v} J] :
    J ⥤ Discrete (ConnectedComponents J) :=
  functorToDiscrete _ id

namespace mk

end mk

namespace liftFunctor

end liftFunctor

end CategoryTheory.ConnectedComponents
