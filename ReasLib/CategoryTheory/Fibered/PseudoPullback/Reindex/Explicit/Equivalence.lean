/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cartesian
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Comparison.Forward.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Projection.Forward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing equivalences for explicit pseudo-pullback fibers

This file organizes the comparison between actual reindexing in a fibred pseudo-pullback and
componentwise reindexing in its categorical-pullback fiber model. The reusable owner is
`Fiber.reindex`; the selected-cleavage facade is defined separately from that owner.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v uX uY uS vX vY vS

namespace CategoryTheory

namespace BasedCategory.PseudoPullback

open BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

namespace Fiber.reindex

namespace iso

end iso

end Fiber.reindex

end BasedCategory.PseudoPullback

end CategoryTheory
