/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction

/-!
# Restriction and coherent derived modules

This module collects the closure properties of coherent module sheaves and
their restriction along open immersions. It also exports the categorical
constructions that restrict the derived functor of an exact functor to
bounded-below, bounded-above, and bounded derived categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ExactFunctor.Derived.Bounded

universe u w

namespace AlgebraicGeometry.Scheme.DerivedCoh

end AlgebraicGeometry.Scheme.DerivedCoh
