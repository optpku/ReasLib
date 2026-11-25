module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

universe u

variable {X : Type u} [NormedAddCommGroup X]

/-- The distance-penalized objective adds to `f x` the distance from `x` to the feasible set `Y`,
weighted by the coefficient `σ`. -/
noncomputable def distancePenaltyObjective (f : X → ℝ) (Y : Set X) (σ : ℝ) : X → ℝ :=
  fun x ↦ f x + σ * Metric.infDist x Y

/-- The distance-penalized objective at `x` has value `f x + σ * Metric.infDist x Y`. -/
theorem distancePenaltyObjective_apply
    (f : X → ℝ) (Y : Set X) (σ : ℝ) (x : X) :
    distancePenaltyObjective f Y σ x = f x + σ * Metric.infDist x Y := rfl

/-- At a point `x ∈ Y`, the distance penalty vanishes and the penalized objective equals `f x`. -/
theorem distancePenaltyObjective_eq_of_mem
    (f : X → ℝ) (Y : Set X) (σ : ℝ) {x : X} (hx : x ∈ Y) :
    distancePenaltyObjective f Y σ x = f x := by
  rw [distancePenaltyObjective_apply, Metric.infDist_zero_of_mem hx, mul_zero, add_zero]
