/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Construction
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pseudofunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit reindexing and pointwise pullback pseudofunctors

This module re-exports the explicit reindexing functors for categorical
pullbacks of fibers, together with their identity and composition comparisons.
It also re-exports the construction module for pointwise categorical pullbacks
of category-valued pseudofunctors and their indexed projections.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v uX uY uS vX vY vS

namespace CategoryTheory

namespace BasedCategory.PseudoPullback.reindex.explicit

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

end BasedCategory.PseudoPullback.reindex.explicit

end CategoryTheory
