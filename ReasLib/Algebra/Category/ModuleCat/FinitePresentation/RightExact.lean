/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Finitely presented modules and right-exact functors

This module re-exports finite presentation for bundled modules, the passage
between right modules and left modules over the opposite ring, and bundled
right-exact functors, which preserve finite colimits. It also re-exports
additive functors and the preadditive structure on the one-object category
associated to a ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u w z

namespace CategoryTheory.ModuleCat

end CategoryTheory.ModuleCat
