/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.GradedObject.Duality
public import ReasLib.CategoryTheory.Pretriangulated.Homological.Opposite
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Cohomology and duality for representability on perfect complexes

This module re-exports perfect derived categories over a field, coherent
modules, and regular and proper scheme theory. It also exposes degreewise
cohomology conditions on bounded derived categories, dual pairings of graded
vector spaces, and opposite-category formulations of homological functors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded
open scoped CategoryTheory.Pretriangulated.Opposite
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

end AlgebraicGeometry.SchemeOverField.PerfectDerived

end
