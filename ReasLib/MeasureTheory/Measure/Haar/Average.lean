/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Integral.PowerMean
public import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Tactic.FieldSimp

/-!
# Nested balls and differentiation of Haar averages

A comparison of means only uses the radius ratio, even if the centers differ.
Open balls can be used in differentiation, also in dimension zero.
-/

public section

open Set Metric Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F}

theorem Measure.closedBall_ae_eq_ball_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) : closedBall x r =ᵐ[μ] ball x r := by
  refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  rw [μ.addHaar_closedBall x hr.le, μ.addHaar_ball_of_pos x hr]

theorem Measure.addHaar_real_ball_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    μ.real (ball x r) = r ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
  rw [measureReal_def, μ.addHaar_ball_of_pos x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

omit [CompleteSpace F] in
/-- Averages cancel the change of volume under a positive homothety. -/
theorem Measure.setAverage_ball_add_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (u : E → F) (x : E) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (⨍ y in ball 0 r, u (x + t • y) ∂μ) = ⨍ y in ball x (t * r), u y ∂μ := by
  rw [setAverage_eq, setAverage_eq, μ.setIntegral_ball_add_smul _ x r ht, smul_smul,
    μ.addHaar_real_ball_of_pos 0 hr, μ.addHaar_real_ball_of_pos x (mul_pos ht hr),
    mul_pow, mul_assoc, mul_inv_rev (t ^ _) (r ^ _ * _)]

/-- Comparing an arbitrary subball with its enclosing ball. -/
theorem IntegrableOn.norm_setAverage_sub_setAverage_ball_le {x c : E} {r s : ℝ}
    (hu : IntegrableOn u (ball x r) μ) (hr : 0 < r) (hs : 0 < s)
    (hsub : ball c s ⊆ ball x r) :
    ‖(⨍ z in ball c s, u z ∂μ) - ⨍ z in ball x r, u z ∂μ‖ ≤
      (r / s) ^ Module.finrank ℝ E * ⨍ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ ∂μ := by
  have hpos : 0 < μ.real (ball c s) :=
    ENNReal.toReal_pos (measure_ball_pos μ c hs).ne' measure_ball_lt_top.ne
  refine (hu.norm_setAverage_sub_setAverage_le hsub hpos measure_ball_lt_top.ne).trans_eq ?_
  rw [setAverage_eq (f := fun z => ‖u z - ⨍ w in ball x r, u w ∂μ‖), smul_eq_mul,
      μ.addHaar_real_ball_of_pos c hs, μ.addHaar_real_ball_of_pos x hr, div_pow]
  field_simp

/-- Lebesgue differentiation on an open set. Only local integrability near
the evaluation point matters, and the radii can tend to zero in any way. -/
theorem IntegrableOn.ae_tendsto_setAverage_ball {s : Set E}
    (hu : IntegrableOn u s μ) (hs : IsOpen s) :
    ∀ᵐ x ∂μ.restrict s, Tendsto (fun r => ⨍ y in ball x r, u y ∂μ) (𝓝[>] 0) (𝓝 (u x)) := by
  have hf := (hu.integrable_indicator hs.measurableSet).locallyIntegrable
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 0).ae_tendsto_average hf]
    with x hx hxs
  have h : Tendsto (fun r => ⨍ y in closedBall x r, s.indicator u y ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (u x)) := by
    rw [← indicator_of_mem hxs u]
    exact hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 0)
      (fun _ => x) id tendsto_id
      (Eventually.of_forall fun r => mem_closedBall_self (by simp)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hxs)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with r hr hrδ
  refine (setAverage_congr (f := s.indicator u) (μ.closedBall_ae_eq_ball_of_pos x hr)).trans ?_
  exact setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun y hy =>
    indicator_of_mem (hsub (ball_subset_ball (le_of_lt hrδ) hy)) u)

/-- Differentiation along arbitrary averaging sets with a uniform comparison
to shrinking balls. Neither a nesting assumption nor regular boundaries are needed. -/
theorem LocallyIntegrable.ae_tendsto_setAverage_of_subset_closedBall
    (hu : LocallyIntegrable u μ) {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝[>] 0)) {S : E → ι → Set E} {K : ℝ}
    (hS : ∀ x, ∀ᶠ i in l, S x i ⊆ closedBall x (δ i) ∧
      0 < μ.real (S x i) ∧ μ.real (closedBall x (δ i)) ≤ K * μ.real (S x i)) :
    ∀ᵐ x ∂μ, Tendsto (fun i => ⨍ y in S x i, u y ∂μ) l (𝓝 (u x)) := by
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 0).ae_tendsto_average_norm_sub hu]
    with x hx
  have h := hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 0)
    (fun _ => x) δ hδ (Eventually.of_forall fun i => mem_closedBall_self (by simp)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => K * ⨍ y in closedBall x (δ i), ‖u y - u x‖ ∂μ) l (𝓝 0) from
      by simpa only [mul_zero, Function.comp_def] using h.const_mul K)
  filter_upwards [hS x] with i hi
  rw [dist_eq_norm]
  exact (hu.integrableOn_isCompact (isCompact_closedBall x (δ i))).norm_setAverage_sub_const_le_mul
    hi.1 hi.2.1 (hi.2.1.trans_le (measureReal_mono hi.1 measure_closedBall_lt_top.ne))
      _ hi.2.2

end MeasureTheory
