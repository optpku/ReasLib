module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.BestValue.Lipschitz

public section

open MeasureTheory

namespace EllipsoidMethod

/-- Suppose `xStar` minimizes `f` on its closed ball of radius `R`, where `f` is
`M`-Lipschitz. If the selected sample `xSeq (i k)` is in that ball and its distance
from `xStar` satisfies the geometric bound with volume ratio
`(volume (Metric.closedBall x0 R)).toReal / (volume Q).toReal`, then the minimum
objective value over indices zero through `i k`, minus `f xStar`, is at most
`M` times that bound. The prefix minimum is bounded by the selected sample value,
whose gap is controlled by Lipschitz continuity on the ball. -/
theorem best_value_gap_le_of_volume_ratio_decay {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar x0 : EuclideanSpace ℝ (Fin n)} {R : ℝ} {M : NNReal} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {i : ℕ → ℕ} (k : ℕ)
    (_hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar)
    (hf_lipschitz : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hselected_mem : xSeq (i k) ∈ Metric.closedBall xStar R)
    (hselected_dist :
      ‖xSeq (i k) - xStar‖ ≤
        R *
          Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
            Real.rpow
              ((volume (Metric.closedBall x0 R)).toReal / (volume Q).toReal)
              (1 / (n : ℝ))) :
    (⨅ j : Fin (i k + 1), f (xSeq j)) - f xStar ≤
      (M : ℝ) * R *
        Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            ((volume (Metric.closedBall x0 R)).toReal / (volume Q).toReal)
            (1 / (n : ℝ)) := by
  have hR : 0 ≤ R := le_trans dist_nonneg (Metric.mem_closedBall.mp hselected_mem)
  have hxStar_mem : xStar ∈ Metric.closedBall xStar R := Metric.mem_closedBall_self hR
  rw [← dist_eq_norm] at hselected_dist
  rw [← best_achieved_function_value_eq_iInf f xSeq (i k)]
  simpa only [mul_assoc] using
    best_achieved_function_value_sub_le_mul_of_dist_le f xSeq (i k)
      hf_lipschitz hselected_mem hxStar_mem hselected_dist

end EllipsoidMethod

end
