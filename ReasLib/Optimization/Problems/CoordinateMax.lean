module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax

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
