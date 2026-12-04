/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Finitely presented modules and additive functors

This module re-exports finite presentation for bundled modules, including their
role in generating modules under filtered colimits. It also re-exports additive
functors between preadditive categories, which preserve addition on hom groups,
and their interaction with biproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v w z

namespace ModuleCat

end ModuleCat
