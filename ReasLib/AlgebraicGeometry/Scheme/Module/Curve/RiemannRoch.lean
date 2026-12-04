/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IntegerDegree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.DimensionOne
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Imports for Riemann–Roch on curves

This module re-exports coherent and reflexive sheaves, vector bundle degree,
and scalar actions on sheaf cohomology. It also brings together the modules
for proper dualizing complexes, Gorenstein and Cohen–Macaulay schemes, and
equidimensionality.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme Scheme.Hom Scheme.Modules
open Scheme.DerivedQCoh
open ProperDualizingComplex
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
