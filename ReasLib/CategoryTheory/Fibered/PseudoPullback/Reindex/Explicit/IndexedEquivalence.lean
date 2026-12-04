/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Equivalence

import Mathlib.Tactic.CrossRefAttribute

/-!
# Indexed comparisons for explicit pseudo-pullback fibers

This module brings together the explicit-cleavage pseudofunctor setup and the fiber
comparisons for pseudo-pullbacks. The comparisons relate reindexing along an arrow of
the base to reindexing the two components of an object in the categorical pullback of
the fibers.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open Opposite
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v uX uY uS vX vY vS

namespace CategoryTheory

namespace BasedCategory.PseudoPullback.Fiber.reindex.indexed

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

namespace fst

end fst

namespace snd

end snd

end BasedCategory.PseudoPullback.Fiber.reindex.indexed

end CategoryTheory
