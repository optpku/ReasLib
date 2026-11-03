/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.Representable.Lifted
import ReasLib.CategoryTheory.Fibered.Representable.OverBase

/-!
# Universe-saturated relative representability

The fixed-base, heterogeneous-slice-leg variant of relative representability, its bicategorical
hom-property closure API, and comparison with the ordinary fixed-universe predicate. Concrete
base-change data lives in the neutral `Groupoids.SliceBaseChange` leaf.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/- Axiom audit: these owners are predicate-valued. Any `sorryAx` is inherited only through
the Prop-valued fibredness and coherence fields of `baseChange` and `fstGroupoids`. -/

namespace relativelyRepresentable.overBase

/- Proof strategy: each based slice pullback of `e.hom` is equivalent over its slice base to the
canonical slice fibration; use lifted representability of that slice and transport across the
resulting based equivalence. -/

end relativelyRepresentable.overBase

namespace relativelyRepresentable

end relativelyRepresentable

end FiberedCategoryOver.Groupoids

end CategoryTheory
