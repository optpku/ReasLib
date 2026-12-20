/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summable reciprocals with weights bounded away from zero

Convergence forces the denominators to escape every bounded set, even
with an unordered index type. An additive perturbation bounded on the
negative side cannot spoil absolute convergence.
-/

public section

open Filter Topology
variable {ι : Type*} {w d e : ι → ℝ} {c : ℝ}

theorem Summable.tendsto_denominator_atTop (h : Summable (fun i ↦ w i / d i))
    (hc : 0 < c) (hw : ∀ i, c ≤ w i) (hd : ∀ i, 0 < d i) :
    Tendsto d cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have hb : 0 < |b| + 1 := by positivity
  filter_upwards [h.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (div_pos hc hb))] with i hi
  have hle := (div_lt_div_iff₀ (hd i) hb).mp hi
  exact (le_abs_self b).trans (le_of_mul_le_mul_left
    (by nlinarith only [hle, hc, mul_le_mul_of_nonneg_right (hw i) hb.le]) hc)

theorem Summable.div_of_le_add (h : Summable (fun i ↦ w i / d i))
    (hc : 0 < c) (hw : ∀ i, c ≤ w i) (hd : ∀ i, 0 < d i)
    {C : ℝ} (he : ∀ i, d i ≤ e i + C) : Summable (fun i ↦ w i / e i) := by
  refine Summable.of_norm_bounded_eventually (h.mul_left 2) ?_
  filter_upwards [(h.tendsto_denominator_atTop hc hw hd).eventually
    (eventually_gt_atTop (2 * C))] with i hi
  have hi₀ := hd i
  have hei : 0 < e i := by linarith [he i]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (hc.trans_le (hw i)) hei), ← mul_div_assoc,
    div_le_div_iff₀ hei hi₀]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show d i ≤ 2 * e i by linarith [he i]) (hc.le.trans (hw i))]
