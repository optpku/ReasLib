/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections

/-!
# Global sections and dimension for linear series

This module re-exports the constructions that view global sections of a
module sheaf on a scheme over a field as a vector space over that field.
It also exports finite rank for measuring the dimension of a space of
sections and the cohomological and rank machinery used to study degrees
of vector bundles on proper curves.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace LinearSeries

end LinearSeries

end AlgebraicGeometry
