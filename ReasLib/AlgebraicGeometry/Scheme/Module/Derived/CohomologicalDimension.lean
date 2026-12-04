/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.RightDerived.Bounds
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Preservation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Limit.Truncation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import Mathlib.Order.WithBotTop

/-!
# Cohomological dimension and derived modules on schemes

This module collects cohomological dimension for additive functors and
cohomological bounds for unbounded right derived functors. Its public imports
also cover limit preservation in derived categories, limits of truncations
for scheme modules, and the Grothendieck abelian structure of module
categories on ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.TStructure Functor.RightDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.DerivedQCoh

end
