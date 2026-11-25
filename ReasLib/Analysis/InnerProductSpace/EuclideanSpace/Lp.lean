module

public import Mathlib.Analysis.InnerProductSpace.PiL2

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
