/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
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

/-- Expand the squared norm in `ℝ³` as the sum of squares of coordinates. -/
protected lemma Internal.norm_sq_eq_sum_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- A real Euclidean vector is the sum of its coordinate vectors. -/
protected theorem Internal.sum_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i, v i • EuclideanSpace.single i 1) = v := by
  classical
  ext i
  simp [Pi.single_apply]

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
