/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute

-- Import decisions:
-- * `BaseProjection` owns the deterministic transport out of the universe-closed base.
-- * `PseudoPullback.Cone` owns pseudo-pullback cones and their leg data.
-- * `UnderlyingFunctorIso` owns the passage from a 2-cell of fibred categories to a natural
--   isomorphism of total functors.
public import ReasLib.CategoryTheory.Fibered.Groupoids.BaseProjection.PseudoPullback
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso

/-!
# Basic cone target comparison for relative representability

This leaf turns a pseudo-pullback cone over the canonical base projection into the ordinary
self-pullback functor of its two total legs.  It owns the resulting functor and its object and morphism computations.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.PseudoPullbackComparison

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The lift and `pullbackDown` retain the first object field definitionally. -/

/- The lift and `pullbackDown` retain the second object field definitionally. -/

/- Compute postcomposition and leg transport directly; the categorical-pullback lift retains
the cone comparison definitionally. -/

/- The lift and `pullbackDown` retain the first morphism field definitionally. -/

/- The lift and `pullbackDown` retain the second morphism field definitionally. -/

end

end FiberedCategoryOver.Groupoids.PseudoPullbackComparison

end CategoryTheory
