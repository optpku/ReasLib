/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Integral.Campanato
public import ReasLib.MeasureTheory.Measure.Haar.Average
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Campanato estimates for the precise representative

For finite-dimensional normed domains and Banach targets the averages over
concentric balls have a limit at every interior point. Comparing two averages
through a common subball gives a Hölder bound for that representative.
The exponent is any real number at least one in the integral estimate.
-/

public section

open Set Metric Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F}
  {x₀ x y z : E} {R r s p α V : ℝ}

local notation "d" => Module.finrank ℝ E

/-- The precise representative is defined using all radii decreasing to zero. -/
noncomputable def preciseRepresentative (μ : Measure E) (u : E → F) (x : E) : F :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t => ⨍ z in ball x t, u z ∂μ)

theorem IntegrableOn.preciseRepresentative_ae_eq {S : Set E} (hu : IntegrableOn u S μ)
    (hs : IsOpen S) : preciseRepresentative μ u =ᵐ[μ.restrict S] u := by
  filter_upwards [hu.ae_tendsto_setAverage_ball hs] with x hx
  exact hx.limUnder_eq

/-- Integral Campanato decay on every subball of the given ball. -/
def IsCampanatoOn (μ : Measure E) (u : E → F) (x₀ : E) (R p α V : ℝ) : Prop :=
  ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → r ≤ R → ball x r ⊆ ball x₀ R →
    MemLp u (ENNReal.ofReal p) (μ.restrict (ball x r)) ∧
      (∫ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ ^ p ∂μ) ≤
        V * r ^ ((d : ℝ) + p * α)

/-- The coefficient in the comparison between a ball and a subball of at
least half its radius. -/
noncomputable def campanatoFactor (μ : Measure E) (p V : ℝ) : ℝ :=
  ((2 : ℝ) ^ d * V / μ.real (ball 0 1)) ^ p⁻¹

omit [BorelSpace E] in
theorem Measure.real_unitBall_pos (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < μ.real (ball 0 1) :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

omit [BorelSpace E] in
theorem campanatoFactor_one (μ : Measure E) [μ.IsAddHaarMeasure] (V : ℝ) :
    campanatoFactor μ 1 (V * μ.real (ball 0 1)) = (2 : ℝ) ^ d * V := by
  rw [campanatoFactor, inv_one, Real.rpow_one, ← mul_assoc, mul_div_cancel_right₀ _ μ.real_unitBall_pos.ne']

namespace IsCampanatoOn

omit [CompleteSpace F] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem of_memLp {S : Set E} (hu : MemLp u (ENNReal.ofReal p) (μ.restrict S))
    (hsub : ball x₀ R ⊆ S)
    (h : ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → r ≤ R → ball x r ⊆ ball x₀ R →
      (∫ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ ^ p ∂μ) ≤ V * r ^ ((d : ℝ) + p * α)) :
    IsCampanatoOn μ u x₀ R p α V :=
  fun _ _ hr hrR hs =>
    ⟨hu.mono_measure (Measure.restrict_mono_set μ (hs.trans hsub)), h hr hrR hs⟩

omit [CompleteSpace F] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem of_integral_sq {S : Set E} (hu : MemLp u 2 (μ.restrict S)) (hsub : ball x₀ R ⊆ S)
    (h : ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → r ≤ R → ball x r ⊆ ball x₀ R →
      (∫ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ ^ 2 ∂μ) ≤
        V * r ^ ((d : ℝ) + 2 * α)) :
    IsCampanatoOn μ u x₀ R 2 α V := by
  refine of_memLp (S := S) (by simpa using hu) hsub ?_
  intro x r hr hrR hs
  simpa only [Real.rpow_two] using h hr hrR hs

omit [CompleteSpace F] in
theorem of_average (hu : ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → r ≤ R → ball x r ⊆ ball x₀ R →
    IntegrableOn u (ball x r) μ ∧
    (⨍ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ ∂μ) ≤ V * r ^ α) :
    IsCampanatoOn μ u x₀ R 1 α (V * μ.real (ball 0 1)) := by
  intro x r hr hrR hs
  obtain ⟨hi, h⟩ := hu hr hrR hs
  refine ⟨by rw [ENNReal.ofReal_one, memLp_one_iff_integrable]; exact hi, ?_⟩
  have hm : 0 < μ.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hm, μ.addHaar_real_ball_of_pos _ hr] at h
  simp only [Real.rpow_one, one_mul, Real.rpow_add hr, Real.rpow_natCast]
  exact h.trans_eq (by ring)

variable (h : IsCampanatoOn μ u x₀ R p α V) (hp : 1 ≤ p) (hV : 0 ≤ V)

include h hp hV

omit [CompleteSpace F] in
theorem meanOscillation_le (hr : 0 < r) (hrR : r ≤ R) (hs : ball x r ⊆ ball x₀ R) :
    (⨍ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ ∂μ) ≤
      (V / μ.real (ball 0 1)) ^ p⁻¹ * r ^ α := by
  have hb := h hr hrR hs
  exact hb.1.meanOscillation_le_of_power hp
    μ.real_unitBall_pos hV hr
    (by rw [μ.addHaar_real_ball_of_pos x hr, Real.rpow_natCast, mul_comm]) hb.2

theorem dist_average_le (hr : 0 < r) (hrR : r ≤ R) (hs : ball x r ⊆ ball x₀ R)
    (hsr : r / 2 ≤ s) (hsub : ball z s ⊆ ball x r) :
    dist (⨍ w in ball z s, u w ∂μ) (⨍ w in ball x r, u w ∂μ) ≤
      campanatoFactor μ p V * r ^ α := by
  have hb := h hr hrR hs
  rw [dist_eq_norm, campanatoFactor]
  have hpos := (half_pos hr).trans_le hsr
  have hm : μ.real (ball 0 1) * (r / 2) ^ (d : ℝ) ≤ μ.real (ball z s) := by
    rw [μ.addHaar_real_ball_of_pos z hpos, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hr).le hsr _) measureReal_nonneg
  simpa only [Real.rpow_natCast] using hb.1.norm_setAverage_sub_setAverage_le_of_power
    hp hsub measure_ball_lt_top.ne
    μ.real_unitBall_pos
    hV hr hm hb.2

theorem tendsto_average_and_dist_le (hα : 0 < α) (hr : 0 < r) (hrR : r ≤ R)
    (hs : ball x r ⊆ ball x₀ R) :
    Tendsto (fun t => ⨍ z in ball x t, u z ∂μ) (𝓝[>] 0) (𝓝 (preciseRepresentative μ u x)) ∧
    dist (⨍ z in ball x r, u z ∂μ) (preciseRepresentative μ u x) ≤
      campanatoFactor μ p V * r ^ α / (1 - 2 ^ (-α)) :=
  Metric.tendsto_limUnder_of_comparable_scales hr hα fun _ ht _ hw =>
    h.dist_average_le hp hV ht.1 (ht.2.trans hrR) ((ball_subset_ball ht.2).trans hs)
      hw.1 (ball_subset_ball hw.2)

theorem tendsto_average (hα : 0 < α) (hx : x ∈ ball x₀ R) :
    Tendsto (fun t => ⨍ z in ball x t, u z ∂μ) (𝓝[>] 0) (𝓝 (preciseRepresentative μ u x)) := by
  have hr := sub_pos.mpr (mem_ball.mp hx)
  exact (h.tendsto_average_and_dist_le hp hV hα hr (sub_le_self _ dist_nonneg)
    (ball_subset_ball' (by linarith))).1

theorem dist_average_same_radius_le (hr : 0 < r) (hrR : r ≤ R)
    (hx : ball x r ⊆ ball x₀ R) (hy : ball y r ⊆ ball x₀ R) (hxy : dist x y ≤ r) :
    dist (⨍ z in ball x r, u z ∂μ) (⨍ z in ball y r, u z ∂μ) ≤
      2 * (campanatoFactor μ p V * r ^ α) := by
  let z := midpoint ℝ x y
  have hzx : ball z (r / 2) ⊆ ball x r := by
    apply ball_subset_ball'
    rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hzy : ball z (r / 2) ⊆ ball y r := by
    apply ball_subset_ball'
    rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [two_mul]
  exact (dist_triangle_left _ _ _).trans (add_le_add
    (h.dist_average_le hp hV hr hrR hx le_rfl hzx)
    (h.dist_average_le hp hV hr hrR hy le_rfl hzy))

/-- The same representative works at every scale. The estimate uses the
actual distance on the inner ball and a comparison to the outer mean for
pairs farther than half the outer radius apart. -/
theorem dist_preciseRepresentative_le (hα : 0 < α) (hR : 0 < R)
    (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2)) :
    dist (preciseRepresentative μ u x) (preciseRepresentative μ u y) ≤
      2 * campanatoFactor μ p V * ((1 - 2 ^ (-α))⁻¹ + 2 ^ α) * dist x y ^ α := by
  by_cases he : x = y
  · simp [he, Real.zero_rpow hα.ne']
  let δ := dist x y
  let r := min δ (R / 2)
  let K := campanatoFactor μ p V
  let a (z : E) := ⨍ w in ball z r, u w ∂μ
  have hδ : 0 < δ := dist_pos.mpr he
  have hr : 0 < r := lt_min hδ (half_pos hR)
  have hsmall : r ≤ R / 2 := min_le_right _ _
  have hrR := hsmall.trans (half_le_self hR.le)
  have hK : 0 ≤ K := by unfold K campanatoFactor; positivity
  have hq : 2 ^ (-α) < (1 : ℝ) :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hsub (z) (hz : z ∈ ball x₀ (R / 2)) : ball z r ⊆ ball x₀ R :=
    ball_subset_ball' (by linarith [mem_ball.mp hz])
  have ht (z) (hz : z ∈ ball x₀ (R / 2)) :
      dist (a z) (preciseRepresentative μ u z) ≤ K * δ ^ α / (1 - 2 ^ (-α)) :=
    (h.tendsto_average_and_dist_le hp hV hα hr hrR (hsub z hz)).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr.le (min_le_left _ _) hα.le) hK) (sub_nonneg.mpr hq.le))
  have hab : dist (a x) (a y) ≤ 2 * (K * (2 * δ) ^ α) := by
    rcases le_total δ (R / 2) with hd | hd
    · refine (h.dist_average_same_radius_le hp hV hr hrR (hsub x hx) (hsub y hy)
        (le_min le_rfl hd)).trans ?_
      have hle : r ≤ 2 * δ := (min_le_left _ _).trans (by linarith)
      gcongr
    · have houter (z) (hz : z ∈ ball x₀ (R / 2)) :
          dist (a z) (⨍ w in ball x₀ R, u w ∂μ) ≤ K * (2 * δ) ^ α :=
        (h.dist_average_le hp hV hR le_rfl Set.Subset.rfl (le_min hd le_rfl) (hsub z hz)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le (by linarith) hα.le) hK)
      rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (houter _ hx) (houter _ hy))
  refine (Metric.dist_le_of_approximations (ht _ hx) (ht _ hy) hab).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hδ.le]
  change _ = 2 * K * _ * δ ^ α
  ring

theorem exists_holder_representative (hα : 0 < α) (hR : 0 < R) :
    ∃ v : E → F, v =ᵐ[μ.restrict (ball x₀ R)] u ∧
      ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2), ‖v x - v y‖ ≤
        2 * campanatoFactor μ p V * ((1 - 2 ^ (-α))⁻¹ + 2 ^ α) * ‖x - y‖ ^ α := by
  let _ : IsFiniteMeasure (μ.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn u (ball x₀ R) μ :=
    (h hR le_rfl Set.Subset.rfl).1.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  refine ⟨_, hi.preciseRepresentative_ae_eq isOpen_ball, fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using h.dist_preciseRepresentative_le hp hV hα hR hx hy

omit h hp [BorelSpace E] [FiniteDimensional ℝ E] in
theorem holder_constant_nonneg (μ : Measure E) (p : ℝ) [μ.IsAddHaarMeasure] (hα : 0 < α) :
    0 ≤ 2 * campanatoFactor μ p V * ((1 - 2 ^ (-α))⁻¹ + 2 ^ α) := by
  have := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hα))
  unfold campanatoFactor
  positivity

theorem dist_le_of_continuousOn (hα : 0 < α) (hR : 0 < R) (hu : ContinuousOn u (ball x₀ R))
    (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2)) :
    dist (u x) (u y) ≤
      2 * campanatoFactor μ p V * ((1 - 2 ^ (-α))⁻¹ + 2 ^ α) * dist x y ^ α := by
  obtain ⟨v, hv, hbound⟩ := h.exists_holder_representative hp hV hα hR
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hc : ContinuousOn v (ball x₀ (R / 2)) :=
    ContinuousOn.of_dist_le_rpow (holder_constant_nonneg hV μ p hα) hα fun x hx y hy => by
      simpa only [dist_eq_norm] using hbound x hx y hy
  have he := μ.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hv)
    isOpen_ball hc (hu.mono hsub)
  rw [← he hx, ← he hy, dist_eq_norm, dist_eq_norm]
  exact hbound x hx y hy

end IsCampanatoOn

end MeasureTheory
