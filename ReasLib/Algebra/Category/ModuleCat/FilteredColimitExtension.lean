/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.CategoryTheory.ObjectProperty.FilteredColimitRestriction

/-!
# Restricting functors to finitely presented modules

This module re-exports the finitely presented full subcategory of `ModuleCat` and the
general construction that restricts a filtered-colimit-preserving functor to a full
subcategory. Every module is a filtered colimit of finitely presented modules, so a
functor preserving filtered colimits computes its value on a module from the values on
those stages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v w z

namespace ModuleCat

end ModuleCat
