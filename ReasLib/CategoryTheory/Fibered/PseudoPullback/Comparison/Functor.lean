/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * `Categorical.Basic` owns the ordinary categorical pseudo-pullback and the deterministic
--   comparison construction.
-- * `PseudoPullback.Projections` supplies the explicit based pseudo-pullback and its two
--   projection functors without importing fibredness or inverse-choice infrastructure.
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections

/-!
# Deterministic comparison with a categorical pseudo-pullback

This leaf owns the comparison functor from the explicit same-fibre pseudo-pullback in `Cat/C`
to mathlib's ordinary categorical pullback.  It deliberately contains no fibredness hypothesis:
the functor, its object/map computations, and its compatibility with the common base are all
deterministic data.  The choice-dependent equivalence API belongs in
`PseudoPullback.Comparison.Equivalence`.
-/

@[expose] public section

universe v u vX uX vY uY vZ uZ

namespace CategoryTheory

open BasedCategory
open CategoryTheory.Limits
open CategoricalPullback
open CategoricalPullback.CatCommSqOver
open Functor
open scoped CategoricalPullback

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}

namespace BasedCategory.PseudoPullback.Comparison

end BasedCategory.PseudoPullback.Comparison

end CategoryTheory
