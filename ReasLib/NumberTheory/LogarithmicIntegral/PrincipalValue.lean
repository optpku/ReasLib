/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LogarithmicIntegral.Basic
import ReasLib.Analysis.SpecialFunctions.ExponentialIntegral
import LeanCert.Examples.Li2Base

/-!
# Symmetric form of the principal value

A single cutoff formula identifies the symmetric integral at two
and the additive constant between the two logarithmic integrals.
-/

open Real MeasureTheory Set Filter Topology

namespace li

/-- Splitting at two and reflecting the lower branch gives a bounded integrand. -/
theorem truncate_eq_symmetric {x ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hx : 1 + ε ≤ x) :
    ∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / log t =
      (∫ t in ε..1, Li2.g t) + Li x := by
  have ha := lt_add_of_pos_right (1 : ℝ) hε
  have hb : (1 : ℝ) < 2 := one_lt_two
  have hm : IntervalIntegrable (fun t ↦ 1 / log (1 - t)) volume ε 1 := by
    simpa using ((intervalIntegrable_one_div_log_below (sub_pos.mpr hε')
      (sub_lt_self 1 hε)).comp_sub_left 1).symm
  have hp : IntervalIntegrable (fun t ↦ 1 / log (1 + t)) volume ε 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      (intervalIntegrable_one_div_log ha hb).comp_add_left 1
  simp only [Li2.g_eq]
  rw [truncate_eq hε hε' hx, intervalIntegral.integral_add hp hm,
    intervalIntegral.integral_comp_add_left (fun t ↦ 1 / log t),
    intervalIntegral.integral_comp_sub_left (fun t ↦ 1 / log t),
    sub_self, one_add_one_eq_two, Li, add_comm _ (∫ t in (0 : ℝ)..(1 - ε), 1 / log t),
    add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_log ha hb) (intervalIntegrable_one_div_log hb (ha.trans_le hx))]

/-- Above one the principal value exists, with constant given by the
absolutely convergent symmetric integral. -/
theorem tendsto_truncate {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε ↦ ∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / log t)
      (𝓝[>] 0) (𝓝 (Li2.li2 + Li x)) := by
  refine ((Li2.g_intervalIntegrable_full.tendsto_integral_left_nhdsGT zero_lt_one).add_const
    (Li x)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (sub_pos.mpr hx))] with ε he
  exact (truncate_eq_symmetric he.1 (lt_min_iff.mp he.2).1
    (by linarith [(lt_min_iff.mp he.2).2])).symm

theorem two_eq_symmetric : li 2 = Li2.li2 := by
  have h : li 2 = Li2.li2 + Li 2 := (tendsto_truncate one_lt_two).limUnder_eq
  simpa [Li] using h

theorem sub_Li {x : ℝ} (hx : 1 < x) : li x - Li x = li 2 := by
  rw [two_eq_symmetric, sub_eq_iff_eq_add]
  exact (tendsto_truncate hx).limUnder_eq

end li
