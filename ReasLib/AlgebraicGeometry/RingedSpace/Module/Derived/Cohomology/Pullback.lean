/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure

@[expose] public section

/-!
# Cohomology comparisons for derived pullback

This module provides comparisons between derived pullback and ordinary pullback on cohomology,
including their upper- and lower-cohomology-edge forms.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

end AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology
