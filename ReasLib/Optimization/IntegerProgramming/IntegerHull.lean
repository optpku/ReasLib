module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Optimization.MixedInteger

open scoped IntegerVectorNotation

public section

namespace IntegerHull

variable {n : ℕ}

/-- The pure-integer points of a set `P ⊆ ℝ^n` are its intersection with the embedded integer
lattice. -/
@[expose] def points (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ ℤ^n

/-- A point belongs to the pure-integer points of `P` exactly when it is in `P` and in the
embedded integer lattice. -/
theorem mem_points_iff {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ points P ↔ x ∈ P ∧ x ∈ ℤ^n :=
  Iff.rfl

/-- The pure-integer hull of `P` is the convex hull of its pure-integer points. -/
@[expose] def hull (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (points P)

/-- The pure-integer hull of `P` is the convex hull of its intersection with the embedded
integer lattice. -/
theorem hull_eq_convexHull (P : Set (Fin n → ℝ)) :
    hull P = convexHull ℝ (P ∩ ℤ^n) :=
  rfl

end IntegerHull
