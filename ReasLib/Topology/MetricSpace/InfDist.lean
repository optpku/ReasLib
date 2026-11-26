module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENNReal.Inv

public section

universe u

namespace Metric

/-- In a seminormed additive commutative group, the extended distance from `x` to `S`
is the infimum of `ENNReal.ofReal ‖y - x‖` over all `y ∈ S`. -/
theorem infEDist_eq_iInf_norm_sub {E : Type u} [SeminormedAddCommGroup E] (x : E) (S : Set E) :
    Metric.infEDist x S = (⨅ y ∈ S, ENNReal.ofReal ‖y - x‖) := by
  simp only [Metric.infEDist, edist_dist, dist_eq_norm_sub']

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

/-- For a positive real scale, the scaled extended distance from a point to a set is at
least one exactly when every scaled distance to a point of the set is at least one. -/
theorem one_le_ofReal_mul_infEDist_iff {X : Type*} [PseudoMetricSpace X] {x : X} {S : Set X}
    {a : ℝ} (ha : 0 < a) :
    (1 : ENNReal) ≤ ENNReal.ofReal a * Metric.infEDist x S ↔
      ∀ y ∈ S, 1 ≤ a * dist x y := by
  -- Divide by the positive scale so the infimum can be tested pointwise.
  have ha₀ := ENNReal.ofReal_ne_zero_iff.mpr ha
  have haTop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl ha₀) (Or.inl haTop), Metric.le_infEDist]
  refine forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
  -- Return to real distances after undoing the division at each point.
  rw [ENNReal.div_le_iff_le_mul (Or.inl ha₀) (Or.inl haTop), edist_dist, mul_comm,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le dist_nonneg)

end Metric
