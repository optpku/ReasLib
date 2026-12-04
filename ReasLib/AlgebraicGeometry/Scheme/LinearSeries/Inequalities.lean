/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus

/-!
# Degree and cohomology tools for linear series on curves

This module brings together the degree of line bundles, global sections over
a field, and the definition of a curve as a variety of Krull dimension one.
It also re-exports the properness and cohomology infrastructure used in the
study of arithmetic genus.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSeries

end AlgebraicGeometry.LinearSeries
