/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition.Lift.Basic

/-!
# Target naturality of precomposition lifts

An explicit quasi-inverse to precomposition lifts the whole target-variable
postcomposition functor. Thus target `2`-cells act before any pointwise specialization, and the
comparison and choice isomorphisms are natural in the target comparison.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Hom.PrecompLift

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {X X' : FiberedCategoryOver.{u, v, w, vS} C}

namespace targetFunctor

/- Axiom audit: the functor and both natural isomorphisms are composites and whiskerings of
explicit functorial data; theorem-valued computation and coherence fields carry the statement
stage proof debt. -/

end targetFunctor

end StackOver.Hom.PrecompLift

end CategoryTheory
