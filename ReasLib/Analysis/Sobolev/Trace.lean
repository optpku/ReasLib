/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise trace estimates on a real interval

A continuous scalar function moves by at most the integral of a derivative
bound, as long as the image of the exceptional set is null. Applied to the
squared norm, this gives both the mixed energy estimate for Lipschitz paths
and the endpoint estimate used in iterated traces on cubes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {a b x : ℝ} {s : Set ℝ}

/-- Compare with the minimum value on the interval, then control the range
by the one-dimensional area inequality. No measurability of the majorant
is required. -/
theorem ofReal_le_lintegral_mean_add_deriv
    {q B : ℝ → ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hc : ContinuousOn q (Icc a b))
    (hs : MeasurableSet s) (hnull : volume (q '' (Icc a b \ s)) = 0)
    (hd : ∀ t ∈ Icc a b ∩ s, ∃ v : ℝ, HasDerivAt q v t ∧ |v| ≤ B t) :
    ENNReal.ofReal (q x) ≤
      (∫⁻ t in Icc a b, ENNReal.ofReal (q t / (b - a))) +
        ∫⁻ t in Icc a b, ENNReal.ofReal (B t) := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hc
  have hlen := sub_pos.mpr hab
  have havg : ENNReal.ofReal (q y) ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (q t / (b - a)) := by
    calc
      _ = ∫⁻ _ in Icc a b, ENNReal.ofReal (q y / (b - a)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul' hlen.le,
          div_mul_cancel₀ _ hlen.ne']
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun t ht =>
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hmin ht) hlen.le)
  have hsub : Icc (q y) (q x) ⊆ q '' Icc a b :=
    (isPreconnected_Icc.image q hc).ordConnected.out (mem_image_of_mem q hy) (mem_image_of_mem q hx)
  have him : volume (q '' Icc a b) ≤ volume (q '' (Icc a b ∩ s)) := by
    have hu : q '' (Icc a b ∩ s) ∪ q '' (Icc a b \ s) = q '' Icc a b := by
      rw [← image_union, inter_union_sdiff]
    exact (hu ▸ measure_union_le (μ := volume) (q '' (Icc a b ∩ s))
      (q '' (Icc a b \ s)) : volume (q '' Icc a b) ≤ _).trans_eq (by rw [hnull, add_zero])
  have hm : MeasurableSet (Icc a b ∩ s) := measurableSet_Icc.inter hs
  choose! v hv hb using hd
  have harea := lintegral_image_le_lintegral_abs_det_fderiv_mul volume hm
    (fun t ht => (hv t ht).hasDerivWithinAt.hasFDerivWithinAt) (fun _ => 1)
  simp only [setLIntegral_one, ContinuousLinearMap.det_toSpanSingleton, mul_one] at harea
  have hosc : ENNReal.ofReal (q x - q y) ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (B t) := by
    rw [← Real.volume_Icc]
    exact (measure_mono hsub).trans (him.trans (harea.trans
      ((setLIntegral_mono' hm fun t ht => ENNReal.ofReal_le_ofReal (hb t ht)).trans
        (lintegral_mono_set inter_subset_left))))
  calc
    _ = ENNReal.ofReal (q y + (q x - q y)) := by rw [add_sub_cancel]
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add havg hosc)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E} {B : ℝ → ℝ}

/-- Pointwise control by the mean squared norm and the mixed energy.
The exceptional set may contain every point where the curve fails to be
differentiable, provided its squared-norm image has measure zero. -/
theorem enorm_sq_le_lintegral_energy (hab : a < b) (hx : x ∈ Icc a b)
    (hc : ContinuousOn g (Icc a b)) (hs : MeasurableSet s)
    (hnull : volume ((fun t => ‖g t‖ ^ 2) '' (Icc a b \ s)) = 0)
    (hd : ∀ t ∈ Icc a b ∩ s, ∃ v, HasDerivAt g v t ∧ ‖v‖ ≤ B t) :
    ‖g x‖ₑ ^ 2 ≤ (∫⁻ t in Icc a b, ENNReal.ofReal (‖g t‖ ^ 2 / (b - a))) +
      ∫⁻ t in Icc a b, ENNReal.ofReal (2 * (‖g t‖ * B t)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ofReal_le_lintegral_mean_add_deriv hab hx (hc.norm.pow 2) hs hnull ?_
  intro t ht
  obtain ⟨v, hv, hb⟩ := hd t ht
  refine ⟨_, hv.norm_sq, ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
    (by norm_num)

end Sobolev

/-- An endpoint trace bound on a short interval. The derivative may have a
nonmeasurable majorant. This form can be iterated one coordinate at a time. -/
theorem sobolev_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → E} {b : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : ∀ t ∈ Icc 0 ε, ∃ c, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t in Icc 0 ε, ENNReal.ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
  have hc : ContinuousOn g (Icc 0 ε) :=
    fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hm : AEMeasurable (fun t => ENNReal.ofReal (‖g t‖ ^ 2 / (ε - 0)))
      (volume.restrict (Icc 0 ε)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((hc.norm.pow 2).div_const _)).aemeasurable measurableSet_Icc
  refine (Sobolev.enorm_sq_le_lintegral_energy (B := b) hε (left_mem_Icc.mpr hε.le)
    hc MeasurableSet.univ (by simp) (fun t ht => h t ht.1)).trans ?_
  rw [← lintegral_add_left' hm]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hb := (norm_nonneg _).trans (h t ht).choose_spec.2
  rw [sub_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hprod : 0 ≤ ‖g t‖ * b t := mul_nonneg (norm_nonneg _) hb
  have hle := mul_le_of_le_one_left hprod hε'
  field_simp
  nlinarith only [hle, sq_nonneg (‖g t‖ - b t), sq_nonneg (b t)]
