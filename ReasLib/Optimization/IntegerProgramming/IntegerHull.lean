/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
-/

module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Optimization.MixedInteger

/-!
# Integer points and integer hulls

The integer points of a set in `ℝ^n` are its intersection with the
embedded integer lattice. Inside the unit box they are exactly the
binary points. The integer hull is their real convex hull, which lies
in the affine span of the original set and is nonempty exactly when
there is an integer point.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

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
