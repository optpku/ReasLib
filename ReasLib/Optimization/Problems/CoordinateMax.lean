/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax

/-!
# Coordinate maximum on the Euclidean unit ball

The feasible vectors have sum of squared coordinates at most one. The objective is
the supremum of the coordinates, which is their maximum when the index type is
nonempty. The accompanying lemmas unfold feasibility and objective evaluation.
-/

@[expose] public section

open scoped BigOperators

namespace Optimization

/-- The feasible set and objective for minimizing the supremum of the coordinates over
the Euclidean unit ball in `Fin n → ℝ`. -/
noncomputable def coordinateMaxUnitBallProblem (n : ℕ) :
    Set (Fin n → ℝ) × ((Fin n → ℝ) → ℝ) :=
  ({x | ∑ i, (x i)^2 ≤ (1 : ℝ)}, coordinatewiseMax)

/-- A vector is feasible for the coordinate-maximum problem exactly when the sum of its
squared coordinates is at most one. -/
theorem mem_coordinateMaxUnitBallProblem_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ (coordinateMaxUnitBallProblem n).1 ↔ ∑ i, (x i)^2 ≤ (1 : ℝ) :=
  Iff.rfl

/-- The objective value of the coordinate-maximum problem is the supremum of the range
of the coordinate vector. -/
theorem coordinateMaxUnitBallProblem_apply {n : ℕ} (x : Fin n → ℝ) :
    (coordinateMaxUnitBallProblem n).2 x = sSup (Set.range x) :=
  rfl

end Optimization
