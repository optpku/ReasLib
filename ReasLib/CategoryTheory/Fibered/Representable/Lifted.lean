/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

-- The basic layer owns the ordinary slice model and fixed-owner representability property.
-- The discrete-fibration ULift layer makes the lifted projection compositional by typeclass search.
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universe-resized representable fibred groupoids

Same-owner slice models and representability in universe-saturated bicategories.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/-- The slice projection lifted independently in its object and morphism universes. Its
non-Prop data are the canonical universe-forgetting equivalence followed by `Over.forget U`. -/
@[stacks 0046 "universe-resized slice projection"]
abbrev sliceLift.projection (U : C) :
    Cat.twoULift.{max u v, v, w, vS} (Over U) ⥤ C :=
  Cat.TwoULift.down (Over U) ⋙ Over.forget U

/- Axiom audit: `sliceLift` stores the explicit lifted slice category and projection. Its
`sorryAx` dependency is confined to the Prop-valued groupoid-fibration membership witness. -/

/- Proof strategy: unfold `sliceLift`, the owner total projection, and `ofFunctor`. -/

/- Proof strategy: unfold `sliceLift` and apply `ofFunctor.p`. -/

/- Proof strategy: unfold `IsRepresentable.Lifted`. -/

/- Proof strategy: apply the forward direction of
`IsRepresentable.Lifted.iff_exists_equivalence X`. -/

/- Proof strategy: use `IsRepresentable.Lifted.iff_exists_equivalence` and the generic
equivalence-closure membership criterion. -/

/- Proof strategy: rewrite with `IsRepresentable.Lifted.eq_equivalenceClosure` and use the generic
closure instance. -/

/- Proof strategy: apply `IsRepresentable.Lifted.iff_exists_equivalence` with representing object
`U` and the identity bicategorical equivalence. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
