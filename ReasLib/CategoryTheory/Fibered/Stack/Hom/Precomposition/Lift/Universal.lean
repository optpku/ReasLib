/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition.Lift.Basic

/-!
# Universal property of explicit precomposition lifts

This leaf specializes the universal comparison for a quasi-inverse lift to stack Hom
categories. Downstream users can state uniqueness entirely in terms of `mapFunctor`,
`StackOver.Hom.precomp`, and bicategorical postcomposition.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Hom.PrecompLift.mapFunctor

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {X X' : FiberedCategoryOver.{u, v, w, vS} C}

/- Axiom audit: the canonical isomorphism is the generic data-clean comparison for an explicit
quasi-inverse lift; `sorryAx` is confined to its theorem-valued universal-property API. -/

end StackOver.Hom.PrecompLift.mapFunctor

end CategoryTheory
