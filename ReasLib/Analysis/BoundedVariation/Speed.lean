/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.EMetricSpace.ArcLength
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Topology.EMetricSpace.FiniteDistance
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Speed and length of Lipschitz curves

The right distance quotient, whenever it converges almost everywhere,
integrates to the variation. Distance to a fixed point gives one
inequality. The accumulated variation, as a scalar Lipschitz function,
gives the converse. Neither argument needs a linear structure on the target.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {K : ℝ≥0}
  {v : ℝ → ℝ} {s t a b : ℝ}

/-- The right metric speed of a curve at a time. -/
def HasRightSpeedAt (γ : ℝ → X) (s t : ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ h⁻¹ * (edist (γ t) (γ (t + h))).toReal) (𝓝[>] 0) (𝓝 s)

theorem HasRightSpeedAt.nonneg (h : HasRightSpeedAt γ s t) : 0 ≤ s :=
  ge_of_tendsto h <| (eventually_mem_nhdsWithin).mono fun _ hh ↦
    mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) ENNReal.toReal_nonneg

theorem HasRightSpeedAt.le_of_lipschitz (h : HasRightSpeedAt γ s t)
    (hc : LipschitzWith K γ) : s ≤ K := by
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  have hd := ENNReal.toReal_mono (by finiteness) (hc t (t + u))
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hu'] at hd
  exact (inv_mul_le_iff₀ hu').mpr (by rwa [mul_comm u])

theorem HasRightSpeedAt.mono {Y : Type*} [PseudoEMetricSpace Y] {η : ℝ → Y} {r : ℝ}
    (h : HasRightSpeedAt γ s t) (k : HasRightSpeedAt η r t)
    (hcomp : ∀ y, (edist (γ t) (γ y)).toReal ≤ (edist (η t) (η y)).toReal) : s ≤ r :=
  le_of_tendsto_of_tendsto h k <| (eventually_mem_nhdsWithin).mono fun _ hu ↦
    mul_le_mul_of_nonneg_left (hcomp _) (inv_nonneg.mpr (le_of_lt hu))

theorem HasDerivAt.hasRightSpeedAt {w : ℝ → ℝ} (h : HasDerivAt w s t) :
    HasRightSpeedAt w |s| t := by
  apply h.tendsto_slope_zero_right.abs.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hu'), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, dist_comm, Real.dist_eq]

namespace LipschitzWith

theorem aestronglyMeasurable_speed (h : LipschitzWith K γ)
    (hv : ∀ᵐ t ∂volume, HasRightSpeedAt γ (v t) t) : AEStronglyMeasurable v volume := by
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
    (f := fun u t ↦ u⁻¹ * (edist (γ t) (γ (t + u))).toReal) (fun u ↦ ?_) hv
  have he : Continuous (fun t ↦ (edist (γ t) (γ (t + u))).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous
      (h.continuous.edist (h.continuous.comp (continuous_id.add_const u)))
      (fun _ ↦ (h.edist_lt_top (edist_ne_top _ _)).ne)
  exact (continuous_const.mul he).aestronglyMeasurable

theorem memLp_speed (h : LipschitzWith K γ)
    (hv : ∀ᵐ t ∂volume, HasRightSpeedAt γ (v t) t) {s : Set ℝ} (hs : volume s ≠ ⊤)
    (p : ℝ≥0∞) : MemLp v p (volume.restrict s) := by
  let : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs
  refine MemLp.of_bound (h.aestronglyMeasurable_speed hv).restrict K
    (ae_restrict_of_ae ?_)
  filter_upwards [hv] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ht.nonneg]
  exact ht.le_of_lipschitz h

theorem intervalIntegrable_speed (h : LipschitzWith K γ)
    (hv : ∀ᵐ t ∂volume, HasRightSpeedAt γ (v t) t) (a b : ℝ) :
    IntervalIntegrable v volume a b :=
  IntegrableOn.intervalIntegrable <| memLp_one_iff_integrable.mp <|
    h.memLp_speed hv isCompact_uIcc.measure_lt_top.ne 1

theorem edist_le_integral_speed (h : LipschitzWith K γ)
    (hv : ∀ᵐ t ∂volume, HasRightSpeedAt γ (v t) t) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (∫ t in a..b, v t) := by
  have hf (t : ℝ) := (h.edist_lt_top (edist_ne_top t a)).ne
  let d (t : ℝ) := (edist (γ t) (γ a)).toReal
  have hd : LipschitzWith K d := EMetric.lipschitzWith_toReal_edist_comp h (γ a) hf
  have hac := hd.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  have hle : deriv d ≤ᵐ[volume] v := by
    filter_upwards [hd.ae_differentiableAt_real, hv] with t ht ht'
    refine (le_abs_self _).trans (ht.hasDerivAt.hasRightSpeedAt.mono ht' fun y ↦ ?_)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
    exact EMetric.abs_toReal_edist_sub_le_of_edist_ne_top (hf t) (hf y)
  have hb := intervalIntegral.integral_mono_ae hab hac.intervalIntegrable_deriv
    (h.intervalIntegrable_speed hv a b) hle
  rw [hac.integral_deriv_eq_sub, show d a = 0 by simp [d], sub_zero] at hb
  rw [edist_comm, ← ENNReal.ofReal_toReal (hf b)]
  exact ENNReal.ofReal_le_ofReal hb

/-- A Lipschitz curve with a right speed almost everywhere has length given by its integral. -/
theorem eVariationOn_Icc_eq_integral_speed (h : LipschitzWith K γ)
    (hv : ∀ᵐ t ∂volume, HasRightSpeedAt γ (v t) t) (hab : a ≤ b) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ t in a..b, v t) := by
  have hi := h.intervalIntegrable_speed hv
  apply le_antisymm
  · let F (x : ℝ) := ∫ t in a..x, v t
    have hF (x y : ℝ) : F y - F x = ∫ t in x..y, v t :=
      intervalIntegral.integral_interval_sub_left (hi a y) (hi a x)
    have hm : Monotone F := by
      intro x y hxy
      rw [← sub_nonneg, hF]
      exact intervalIntegral.integral_nonneg_of_ae hxy (hv.mono fun _ ht ↦ ht.nonneg)
    rw [← hF a b]
    apply eVariationOn.Icc_le_of_edist_le hab (hm.monotoneOn _)
    intro x _ y _ hxy
    rw [hF]
    exact h.edist_le_integral_speed hv hxy
  · let V := _root_.variationOnFromTo γ univ a
    have hV : LipschitzWith K V := h.variationOnFromTo a
    have hac := hV.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
    have hl := h.locallyBoundedVariationOn univ
    have hm : Monotone V :=
      fun x y hxy ↦ variationOnFromTo.monotoneOn hl (mem_univ a) (mem_univ x) (mem_univ y) hxy
    have hle : v ≤ᵐ[volume] deriv V := by
      filter_upwards [hv, hV.ae_differentiableAt_real] with t ht ht'
      refine (ht.mono ht'.hasDerivAt.hasRightSpeedAt fun y ↦ ?_).trans_eq
        (abs_of_nonneg hm.deriv_nonneg)
      exact ENNReal.toReal_mono (edist_ne_top _ _)
        (hl.edist_le_variationOnFromTo (mem_univ a) (mem_univ t) (mem_univ y))
    have hbound := intervalIntegral.integral_mono_ae hab (hi a b) hac.intervalIntegrable_deriv hle
    rw [hac.integral_deriv_eq_sub, show V a = 0 from variationOnFromTo.self .., sub_zero] at hbound
    unfold V at hbound
    rw [variationOnFromTo.eq_of_le γ univ hab, univ_inter] at hbound
    exact (ENNReal.ofReal_le_ofReal hbound).trans ENNReal.ofReal_toReal_le

/-- The energy of a Lipschitz curve controls the square of its arc length. -/
theorem eVariationOn_Icc_sq_le_integral_speed_sq (h : LipschitzWith K γ)
    (hv : ∀ᵐ t ∂volume, HasRightSpeedAt γ (v t) t) (hab : a ≤ b) :
    (eVariationOn γ (Icc a b)).toReal ^ 2 ≤ (b - a) * ∫ t in Icc a b, v t ^ 2 := by
  have hs : volume (Icc a b) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr hs
  have hn : 0 ≤ ∫ t in Icc a b, v t :=
    integral_nonneg_of_ae (ae_restrict_of_ae <| hv.mono fun _ ht ↦ ht.nonneg)
  rw [h.eVariationOn_Icc_eq_integral_speed hv hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ENNReal.toReal_ofReal hn]
  simpa only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using
    (h.memLp_speed hv hs 2).integral_sq_le_measure_mul_integral_sq

end LipschitzWith
