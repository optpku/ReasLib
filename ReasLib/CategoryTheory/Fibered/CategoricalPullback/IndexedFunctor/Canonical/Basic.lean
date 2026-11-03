/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.Comparison
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.IndexedFunctor.Chosen

/-!
# Canonical indexed fiber comparison for a categorical pullback

When both legs are presented by selected cleavages, the pullback projection
has an independently selected cleavage as well.  This module changes that
cleavage to the induced one and then applies the selected indexed comparison.
It owns the resulting canonical indexed functor, its objectwise restriction
isomorphism, cartesian characterizations, and naturality formulas.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Limits.CategoricalPullback

end CategoryTheory
