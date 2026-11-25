module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecificLimits.Basic

public section

universe u

namespace Metric

/-- In a pseudometric space, the absolute difference of the infimum distances from
two points to any fixed set is bounded by the distance between the points. This is
the pointwise form of the `1`-Lipschitz bound for the distance to a set. -/
theorem abs_infDist_sub_infDist_le_dist {α : Type u} [PseudoMetricSpace α] {C : Set α} (x y : α) :
    |Metric.infDist x C - Metric.infDist y C| ≤ dist x y := by
  simpa [Real.dist_eq, one_mul] using (Metric.lipschitz_infDist_pt C).dist_le_mul x y

open Filter
open scoped Topology

variable {X : Type u} [PseudoMetricSpace X]
variable {C : Set X} {xₙ : ℕ → X} {κ : ℝ}

/-- If the infimum distances from a sequence to a fixed set contract at each step by a
nonnegative factor `κ`, the distance at index `n` is at most `κ ^ n` times the initial distance. -/
theorem infDist_le_geometric_of_contracts
    (hκ_nonneg : 0 ≤ κ)
    (hdist : ∀ n, Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C) :
    ∀ n, Metric.infDist (xₙ n) C ≤ κ ^ n * Metric.infDist (xₙ 0) C := by
  intro n
  induction n with
  | zero =>
      -- At the initial index the geometric factor is `1`, so the claim is immediate.
      simp
  | succ n ihn =>
      -- Multiply the previous-step estimate by `κ` and use the contractive hypothesis.
      calc
        Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C := hdist n
        _ ≤ κ * (κ ^ n * Metric.infDist (xₙ 0) C) :=
          mul_le_mul_of_nonneg_left ihn hκ_nonneg
        _ = κ ^ (n + 1) * Metric.infDist (xₙ 0) C := by
          rw [pow_succ', mul_assoc]

/-- If the infimum distances from a sequence to a fixed set contract at each step by a factor
`0 ≤ κ < 1`, these distances converge to zero. -/
theorem tendsto_infDist_zero_of_contracts
    (hκ_nonneg : 0 ≤ κ) (hκ_lt_one : κ < 1)
    (hdist : ∀ n, Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C) :
    Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0) := by
  have hgeom := infDist_le_geometric_of_contracts hκ_nonneg hdist
  have hgeom_tendsto :
      Tendsto (fun n ↦ κ ^ n * Metric.infDist (xₙ 0) C) atTop (𝓝 0) := by
    -- The geometric majorant tends to `0` because `κ ^ n → 0`.
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt_one).mul_const
        (Metric.infDist (xₙ 0) C)
  -- Squeeze the nonnegative distance sequence between `0` and its geometric majorant.
  refine squeeze_zero (fun n ↦ Metric.infDist_nonneg) (fun n ↦ hgeom n) hgeom_tendsto

end Metric
