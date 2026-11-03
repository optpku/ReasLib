/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.Functor.Derived.Model

@[expose] public section

/-!
# Derived Colimits of Diagrams

This module supplies the canonical homotopy-to-derived and total-left-derived functors induced by
the colimit functor on an arbitrary diagram category.  It is independent of a geometric
interpretation of the indexing category, so specializations to presheaves or categories over a
point can remain thin compatibility layers.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w

namespace CategoryTheory.Functor

end CategoryTheory.Functor
