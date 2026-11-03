/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.Criteria
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.SmoothLocus
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic

/-!
# Relative Frobenius of varieties

This file records reducedness, variety, and function-field degree properties of the relative
Frobenius of a variety over a field of positive characteristic.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {p : ℕ} {k : Type u} [Field k] [Fact p.Prime] [CharP k p]

end AlgebraicGeometry.SchemeOverField
