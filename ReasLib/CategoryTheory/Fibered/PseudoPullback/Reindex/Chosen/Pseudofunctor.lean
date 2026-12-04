/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Chosen.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctorial reindexing for a chosen pseudo-pullback cleavage

This module collects the chosen reindexing functors on categorical pullbacks of fibers
and their comparison isomorphisms for identities and composition. It also provides access
to the explicit-cleavage setup for organizing the fiber categories as a contravariant
pseudofunctor on the base.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v

namespace CategoryTheory

namespace FiberedCategoryOver.PseudoPullback.reindex.chosen

universe w vT

variable {C : Type u} [Category.{v} C]
variable {X Y S : FiberedCategoryOver.{u, v, w, vT} C}

end FiberedCategoryOver.PseudoPullback.reindex.chosen

end CategoryTheory
