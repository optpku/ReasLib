/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate ℓᵖ norms and unit balls

`EuclideanSpace.lpNorm` evaluates the norm of a real Euclidean vector's
coordinates in the `WithLp p` model. The corresponding closed unit ball
`Set.lpClosedUnitBall` consists of the vectors for which this value is at most
one.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 7.
-/

public section

open scoped ENNReal

namespace EuclideanSpace

/-- The coordinate `ℓ^p` norm on the canonical Euclidean model `ℝ^N`. -/
@[expose] noncomputable def lpNorm (N : ℕ) (p : ℝ≥0∞) : EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ ‖WithLp.toLp p ((EuclideanSpace.equiv (Fin N) ℝ) x)‖

/-- Evaluating `EuclideanSpace.lpNorm N p` recovers the usual `WithLp` coordinate formula. -/
@[simp] theorem lpNorm_apply
    (N : ℕ) (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin N)) :
    lpNorm N p x = ‖WithLp.toLp p ((EuclideanSpace.equiv (Fin N) ℝ) x)‖ :=
  rfl

end EuclideanSpace

namespace Set

/-- The closed unit ball of the `ℓ^p` norm on `ℝ^N`, viewed inside the canonical Euclidean space
`EuclideanSpace ℝ (Fin N)`. -/
@[expose] noncomputable def lpClosedUnitBall (N : ℕ) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | EuclideanSpace.lpNorm N p x ≤ 1}

/-- A vector belongs to the `ℓ^p` closed unit ball exactly when its coordinate `ℓ^p` norm is at
most `1`. -/
theorem mem_lpClosedUnitBall_iff {N : ℕ} {p : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ lpClosedUnitBall N p ↔ EuclideanSpace.lpNorm N p x ≤ 1 := by
  rfl

end Set
