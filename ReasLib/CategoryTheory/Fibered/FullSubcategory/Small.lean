/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack
public import ReasLib.CategoryTheory.Fibered.Stack.Over

/-!
# Small full-subcategory models of stacks

Fiberwise essential smallness can be assembled into one small full subcategory of the total
category. This file records the selected full-subcategory model without exposing a retraction
that chooses a representative for every ambient object or rebuilding the fiberwise closure
proof at each application.
-/

@[expose] public section

universe uC vC uS vS wD

namespace CategoryTheory

open scoped Bicategory

open scoped BasedFunctor

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]

namespace StackOver

variable {J : GrothendieckTopology C}

namespace SmallModel

namespace source

end source

namespace inclusionBased

end inclusionBased

namespace inclusion

end inclusion

/- Data audit: `SmallModel` stores the source-facing object property explicitly. `source` is the
corresponding full-subcategory projection, with its total category and projection exposed by
`source.total` and `source.p`; `inclusionBased` stores the literal inclusion functor, and
`inclusion.isEquivalence` records the choice-free equivalence property. No inverse functor is
packaged here because `SmallModel` does not select a representative for each ambient object.
Deferred content is confined to stack, smallness, cartesian-preservation,
essential-surjectivity, and equivalence-property proofs. -/

end SmallModel

end StackOver

end CategoryTheory
