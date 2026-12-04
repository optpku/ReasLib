/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Length
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.FittingIdeal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Separable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RamificationIndex
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ClosedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification

/-!
# Ramification imports for morphisms of curves

This module collects function-field degrees and separability with
ramification indices computed from maps on local rings. It also exports
the Kähler different, defined by the zeroth Fitting ideal of relative
differentials, and ramification theory over discrete valuation rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k]

end AlgebraicGeometry.Curve
