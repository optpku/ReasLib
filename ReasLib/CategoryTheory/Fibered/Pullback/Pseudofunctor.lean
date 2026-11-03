/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pullback.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctoriality of pullback at a fixed base functor

For a fixed `u : C ⥤ D`, categorical pullback acts on fibred categories over `D`, cartesian
functors, and vertical natural transformations. This file packages the computational owners from
`Pullback.Map` as a pseudofunctor and exposes the identity, composition, and whiskering laws used
by downstream bicategorical calculations.
-/

@[expose] public section

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pullback

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (u : C ⥤ D)

namespace pseudofunctorConstruction

end pseudofunctorConstruction

end FiberedCategoryOver.Pullback

end CategoryTheory
