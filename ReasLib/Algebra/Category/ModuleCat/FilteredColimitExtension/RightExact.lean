/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FilteredColimitExtension.Additive
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Right exactness for filtered-colimit extensions

This module re-exports finitely presented modules, additive functors, and bundled
left exact, right exact, and exact functors. Right exactness is preservation of finite
colimits, which include finite coproducts and cokernels in module categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v w z

namespace ModuleCat

end ModuleCat
