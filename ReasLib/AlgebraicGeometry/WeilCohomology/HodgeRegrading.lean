/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.CategoryTheory.GradedObject.Duality
public import ReasLib.CategoryTheory.GradedObject.Instances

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
