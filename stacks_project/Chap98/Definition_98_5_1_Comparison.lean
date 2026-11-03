/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.RestrictionComparison

/-! Restriction comparisons of fibre categories along commuting squares. -/

@[expose] public section

open CategoryTheory Limits CategoricalPullback Functor
open scoped CategoricalPullback

universe v₁ v₂ u₁ u₂

