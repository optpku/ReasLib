/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product

/-!
# Intersections and dimension-graded cycle groups

This module re-exports the algebraic-cycle intersection module together with
cycle groups graded by dimension, reindexing along equal grades, and fundamental
cycles. It also brings in the product and dimension theory for varieties over a
field.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

end AlgebraicGeometry.CycleGroup
