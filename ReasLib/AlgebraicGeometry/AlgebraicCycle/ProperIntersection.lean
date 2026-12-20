/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.Topology.KrullDimension.ProperIntersection

/-!
# Proper intersections of algebraic cycles

Proper intersection for algebraic cycles requires proper intersection of the closures of every
pair of points carrying nonzero coefficients.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Scheme.{u}}

/-- Two algebraic cycles intersect properly when the closures of every pair of points carrying
nonzero coefficients intersect properly. -/
def IntersectProperly (α β : AlgebraicCycle X ℤ) : Prop :=
  ∀ x y, α x ≠ 0 → β y ≠ 0 →
    TopologicalSpace.Closeds.IntersectProperly
      (TopologicalSpace.Closeds.closure {x}) (TopologicalSpace.Closeds.closure {y})

end AlgebraicGeometry.AlgebraicCycle
