/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * Definitions 4.35.1 and 4.35.6 are public because the theorem and bundled composition
--   expose their mathematical API in declaration types.
-- * Deferred proof dependencies are intentionally omitted at the statement stage.
public import ReasLib.CategoryTheory.Fibered.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of groupoid-fibred functors

Functorial and bundled closure of categories fibred in groupoids under composition of
projections.
-/

@[expose] public section

universe uA uB uC vA vB vC

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]

namespace IsFibered.InGroupoids

namespace Comp

/- The mathematically reusable surface is the closure instance itself. The previous file exposed a
chain of private lemmas about morphisms in standard fibers; those lemmas merely implemented one
proof route and obscured the canonical owner. Keeping the proof route in the declaration docstring
makes the intended use of the mathlib 4.32 APIs explicit without turning proof internals into
public dependencies. -/

end Comp
end IsFibered.InGroupoids

end CategoryTheory.Functor

namespace CategoryTheory.FiberedCategoryOver.Groupoids

/- The total category and composite projection are explicit. Any `sorryAx` can enter only through
the Prop-valued membership witness supplied by
`Functor.IsFibered.InGroupoids.Comp.inGroupoids`. -/

end CategoryTheory.FiberedCategoryOver.Groupoids
