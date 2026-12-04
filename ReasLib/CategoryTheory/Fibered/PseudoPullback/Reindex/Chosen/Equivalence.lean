/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Chosen.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.ChosenCleavage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing comparisons for a chosen pseudo-pullback cleavage

This module reexports the chosen reindexing functors on categorical pullbacks of fibers,
with their identity and composition comparisons. It also exports the explicit framework
for comparing reindexing in a fibred pseudo-pullback with componentwise reindexing in its
fiber model, together with the interface for the selected cleavage.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open Opposite
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v

namespace CategoryTheory

namespace FiberedCategoryOver.PseudoPullback.reindex.chosen

universe w vT

variable {C : Type u} [Category.{v} C]
variable {X Y S : FiberedCategoryOver.{u, v, w, vT} C}

namespace iso

end iso

end FiberedCategoryOver.PseudoPullback.reindex.chosen

end CategoryTheory
