/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.CategoryTheory.DerivedCategory.Homology.Conservative
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Imports for de Rham Leray–Hirsch

This module collects the relative de Rham pushforward and coefficient setting
together with the fibers of scheme morphisms. It re-exports the derived
cohomology framework in which a map can be tested for invertibility by its
effect on cohomology in every degree.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSite.Hom RingedSite.Hom.DerivedAdjunction
open AlgebraicGeometry.Scheme.Modules.Kunneth
open scoped MonoidalCategory

-- Local instance justification (defeq pin): ModuleDerived and singleFunctor must use the canonical derived-category presentation of modules on the coefficient ringed site.

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LerayHirsch

end AlgebraicGeometry.Scheme.DeRham.LerayHirsch
