/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.BaseField
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.IntegralClosure
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Units
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GeometricallyReduced
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion

/-!
# Schemes over a field

Convenience import for the basic slice-category notation, its global-section,
stalk, residue-field, and normalization structures, and completed-local-ring presentations.
-/
