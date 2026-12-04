/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Imports for filtered colimits of module-valued functors

This module re-exports adequacy and the theory of limits and filtered colimits
in group categories. It also provides pointwise limits and colimits in functor
categories and the categorical definitions for preservation of filtered
colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

