/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Preadditive.LeftExact

/-!
# Right-derived functor imports for modules

This module re-exports the construction of right-derived functors by applying an additive
functor to injective resolutions and taking cohomology. It brings together the abelian
category structures on modules and abelian groups, enough injectives for modules, and
the theory of left exact functors.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace CommRing

end CommRing
