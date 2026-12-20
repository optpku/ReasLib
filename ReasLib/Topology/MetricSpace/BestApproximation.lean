/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Set.Graph

/-!
# Best approximations in pseudometric spaces

A best approximation to a point from a set is a member of the set that attains
the infimum of the distances to that point. The set-valued projector assigns to
each point the set of all its best approximations.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 3.
-/

@[expose] public section

universe u

variable {X : Type u} [PseudoMetricSpace X]

/-- A point `p` is a best approximation to `x` from `C` when it lies in `C` and
realizes the distance from `x` to `C`. -/
abbrev IsBestApproximation (x : X) (C : Set X) (p : X) : Prop :=
  p ∈ C ∧ dist x p = Metric.infDist x C

/-- The set-valued projector onto `C` sends `x` to the set of best
approximations to `x` from `C`. -/
def setValuedProjector (C : Set X) : SetValuedOperator X X :=
  fun x ↦ {p | IsBestApproximation x C p}

/-- Membership in the set-valued projector is exactly the best-approximation property. -/
@[simp] theorem mem_setValuedProjector_iff {C : Set X} {x p : X} :
    p ∈ setValuedProjector C x ↔ IsBestApproximation x C p :=
  Iff.rfl

/-- A best approximation is exactly a point of `C` whose distance to `x`
equals `Metric.infDist x C`. -/
@[simp] theorem isBestApproximation_iff_mem_and_dist_eq_infDist (x : X) (C : Set X) (p : X) :
    IsBestApproximation x C p ↔ p ∈ C ∧ dist x p = Metric.infDist x C :=
  Iff.rfl
