/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.Curve.SemistableReduction.Model

/-!
# Extension degrees in semistable reduction

This module reexports the semistable model and arithmetic-genus setup
alongside field-extension base change for curves. Its power-series and
Laurent-series rings provide the valuation ring and fraction field used
in this setting, and the finite-dimensional field-extension API supplies
the notion of extension degree.
-/

universe u

@[expose] public section

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
