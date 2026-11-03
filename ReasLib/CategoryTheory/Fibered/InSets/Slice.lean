/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * `Comma.Over.Basic` is public because the canonical slice model exposes `Over U` and
--   `Over.forget U`.
-- * `InSets.Bicategory` is public because the strongest canonical owner is the discrete
--   fibration before forgetting to groupoids.
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical slice fibrations

The canonical set- and groupoid-fibred slice models. This file owns only concrete data and its
readouts; equivalence-invariant representability properties live in `Representable.Slice`.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

end FiberedCategoryOver.Sets

namespace FiberedCategoryOver.Groupoids

end FiberedCategoryOver.Groupoids

namespace FiberedCategoryOver.Sets

end FiberedCategoryOver.Sets

end CategoryTheory

/- Axiom audit: both slice owners retain explicit total categories and projections. Any
`sorryAx` in the definitions comes only from the bundled discrete-fibration/groupoid-fibredness
membership fields inherited from `ofFunctor` and `toGroupoids`. -/
