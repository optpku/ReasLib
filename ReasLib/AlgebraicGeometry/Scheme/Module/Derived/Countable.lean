/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Countable
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeOver.Countable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Category
public import ReasLib.CategoryTheory.DerivedCategory.Countable
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Countability in derived categories of scheme modules

This module re-exports countability for categories and derived categories,
along with the setting of finite-type schemes over a base. It also
re-exports coherent modules, perfect complexes, and bounded derived
categories specified by a condition on cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
