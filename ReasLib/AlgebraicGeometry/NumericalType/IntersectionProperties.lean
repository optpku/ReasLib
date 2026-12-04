/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.Graph
public import ReasLib.AlgebraicGeometry.NumericalType.IntersectionForm
public import ReasLib.LinearAlgebra.Matrix.NegativeSemidefinite

/-!
# Intersection data of numerical types

This module re-exports the axioms for numerical types, their intersection
graphs and edge counts, and the integral bilinear form represented by the
intersection matrix. It also exposes matrix tools for weighted kernels and
order comparisons under multiplication by a vector.
-/

@[expose] public section

open scoped BigOperators

namespace NumericalType

end NumericalType
