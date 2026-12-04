/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Chosen.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Chosen.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.IndexedEquivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Indexed reindexing for pseudo-pullbacks with chosen cleavages

This module re-exports the chosen-cleavage reindexing modules for pseudo-pullbacks
of fibered categories, including the comparison between the chosen and explicit
constructions. It also re-exports the explicit indexed reindexing module for
fibers of pseudo-pullbacks of based categories.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open Opposite
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v

namespace CategoryTheory

namespace FiberedCategoryOver.PseudoPullback.reindex.chosen.indexed

universe w vT

variable {C : Type u} [Category.{v} C]
variable {X Y S : FiberedCategoryOver.{u, v, w, vT} C}

namespace fst

end fst

namespace snd

end snd

end FiberedCategoryOver.PseudoPullback.reindex.chosen.indexed

end CategoryTheory
