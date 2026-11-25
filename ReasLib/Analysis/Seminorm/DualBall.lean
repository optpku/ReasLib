module

public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

open Metric

universe u

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed dual ball of radius `γ` for the seminorm `p` consists of the continuous
linear functionals satisfying the pointwise estimate `|g x| ≤ γ * p x`. -/
def dualClosedBall (p : Seminorm ℝ E) (γ : ℝ) : Set (StrongDual ℝ E) :=
  {g | ∀ x : E, |g x| ≤ γ * p x}

/-- Membership in `dualClosedBall p γ` is exactly the defining dual support estimate. -/
@[simp] theorem mem_dualClosedBall_iff
    (p : Seminorm ℝ E) (γ : ℝ) (g : StrongDual ℝ E) :
    g ∈ dualClosedBall p γ ↔ ∀ x : E, |g x| ≤ γ * p x :=
  Iff.rfl

/-- For the ambient norm seminorm and a nonnegative radius, `dualClosedBall` is the
operator-norm closed ball centered at zero in the continuous dual. -/
theorem dualClosedBall_normSeminorm_eq_closedBall
    (γ : ℝ) (hγ : 0 ≤ γ) :
    dualClosedBall (normSeminorm ℝ E) γ = closedBall (0 : StrongDual ℝ E) γ := by
  ext g
  rw [mem_dualClosedBall_iff, Metric.mem_closedBall, dist_zero_right]
  simpa only [coe_normSeminorm, Real.norm_eq_abs] using
    (ContinuousLinearMap.opNorm_le_iff (f := g) hγ).symm
