/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization

/-!
# Regrading Hodge bidegrees

The weight function sends a Hodge bidegree `(p, q)` to the single integer
degree `3p - q`. It is a linear combination of the two indices, so adding
bidegrees adds their weights.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace WeilCohomology.HodgeRegrading

/-- The Hodge bidegree `(p, q)` has regraded degree `3 * p - q`. -/
def weight (pq : ℤ × ℤ) : ℤ :=
  3 * pq.1 - pq.2

end WeilCohomology.HodgeRegrading
