/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.RectangularContour.Decay
import ReasLib.MeasureTheory.Integral.Countable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrating regularised partial fractions on vertical lines

For 1 < q < 2 the majorant factors into a summable weight on the poles
and two integrable translates of the power profile of exponent q − 3.
No separation between the poles and no ordering of them is required.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace Complex

variable {q a x y z : ℝ}

private theorem inv_mul_le_of_le (hq : q ∈ Ioo 1 2) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hxy : x ≤ y) (hz' : z ≤ x+y) :
    1 / (z*x*y) ≤ 2 * z⁻¹ ^ q * x ^ (q-3) := by
  have h : z ^ (q-1) * x ^ (2-q) ≤ 2*y := calc
    _ ≤ (2*y) ^ (q-1) * (2*y) ^ (2-q) := by
      gcongr <;> linarith [hq.1, hq.2]
    _ = 2*y := by rw [← Real.rpow_add (by positivity)]; ring_nf; simp
  rw [Real.inv_rpow hz.le, show q-3 = -(3-q) by ring, Real.rpow_neg hx.le,
    show q = (q-1)+1 by ring, Real.rpow_add hz, Real.rpow_one]
  rw [show 3-(q-1+1) = (2-q)+1 by ring, Real.rpow_add hx, Real.rpow_one]
  field_simp
  linarith

private theorem inv_mul_le (hq : q ∈ Ioo 1 2) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hz' : z ≤ x+y) :
    1 / (z*x*y) ≤ 2 * z⁻¹ ^ q * (x ^ (q-3) + y ^ (q-3)) := by
  rw [mul_add]
  rcases le_total x y with h | h
  · exact (inv_mul_le_of_le hq hx hy hz h hz').trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_right_comm z x, add_comm x y] at *
    exact (inv_mul_le_of_le hq hy hx hz h hz').trans (le_add_of_nonneg_left (by positivity))

/-- Bound by a profile at zero and its translate to the height of the pole. -/
theorem norm_partialFraction_mul_le {s p v : ℂ} {C : ℝ} (hq : q ∈ Ioo 1 2)
    (hp : p ≠ 0) (ha : 0 < a) (hs : a ≤ ‖s-p‖) (hC : 0 ≤ C)
    (hv : ‖v‖ ≤ C / (1 + ‖s‖)^2) :
    ‖(1/(s-p) + 1/p) * v‖ ≤ C * (1 + a⁻¹) * 2 * ‖p‖⁻¹ ^ q *
      ((1 + ‖s.im‖) ^ (q-3) + (1 + ‖s.im - p.im‖) ^ (q-3)) := by
  have h0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hd := ha.trans_le hs
  have he : s - p ≠ 0 := norm_pos_iff.mp hd
  have hz : ‖p‖ ≤ (1 + ‖s‖) + (1 + ‖s-p‖) := by
    linarith [norm_sub_norm_le p s, norm_sub_rev s p]
  have hq' := inv_mul_le hq (by positivity) (by positivity) h0 hz
  rw [show 1/(s-p) + 1/p = s / ((s-p)*p) by field_simp; ring,
    norm_mul, norm_div, norm_mul]
  calc
    _ ≤ (1 + ‖s‖) / (‖s-p‖ * ‖p‖) * (C / (1 + ‖s‖)^2) := by gcongr; linarith
    _ = C * (1 + ‖s-p‖⁻¹) * (1 / (‖p‖ * (1 + ‖s‖) * (1 + ‖s-p‖))) := by
      field_simp
      ring
    _ ≤ C * (1 + a⁻¹) * (2 * ‖p‖⁻¹ ^ q * ((1 + ‖s‖) ^ (q-3) +
          (1 + ‖s-p‖) ^ (q-3))) := by
      exact mul_le_mul (by gcongr) hq' (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      have hr : q-3 ≤ 0 := by linarith [hq.2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (add_le_add_right (by simpa using abs_im_le_norm s) _) hr
      · exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (add_le_add_right (by simpa [sub_im] using abs_im_le_norm (s-p)) _) hr

/-- Termwise integration of a canonical-product logarithmic derivative
on a line at positive distance from all poles. -/
theorem hasSum_verticalIntegral_partialFractions {ι : Type*} [Countable ι]
    {p c : ι → ℂ} {F w : ℂ → ℂ} {σ C : ℝ}
    (hq : q ∈ Ioo 1 2) (hp : ∀ i, p i ≠ 0)
    (hs : Summable (fun i ↦ ‖c i‖ * ‖p i‖⁻¹ ^ q))
    (ha : 0 < a) (hsep : ∀ i, a ≤ |σ - (p i).re|)
    (hF : ∀ s : ℂ, s.re = σ → HasSum
      (fun i ↦ c i * (1 / (s - p i) + 1 / p i)) (F s))
    (hw : Continuous (fun t : ℝ ↦ w (σ + t * I)))
    (hC : 0 ≤ C) (hb : ∀ s : ℂ, s.re = σ → ‖w s‖ ≤ C / (1 + ‖s‖)^2) :
    Integrable (fun t : ℝ ↦ F (σ + t * I) * w (σ + t * I)) ∧
    HasSum (fun i ↦ c i * VerticalIntegral'
      (fun s ↦ (1 / (s - p i) + 1 / p i) * w s) σ)
      (VerticalIntegral' (fun s ↦ F s * w s) σ) := by
  let s := fun t : ℝ ↦ (σ : ℂ) + t * I
  let g := fun t : ℝ ↦ (1 + ‖t‖) ^ (q-3)
  have hg : Integrable g := by
    simpa [g, neg_sub] using (integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := 3-q) (by simp; linarith [hq.2]))
  have hd (i : ι) (t : ℝ) : a ≤ ‖s t - p i‖ := (hsep i).trans
    (by simpa [s] using abs_re_le_norm (s t - p i))
  let f := fun i t ↦ c i * ((1 / (s t - p i) + 1 / p i) * w (s t))
  have hfm (i : ι) : AEStronglyMeasurable (f i) := by
    have hn (t : ℝ) : s t - p i ≠ 0 := norm_pos_iff.mp (ha.trans_le (hd i t))
    have hcont : Continuous s := by unfold s; fun_prop
    exact (continuous_const.mul (((continuous_const.div (hcont.sub continuous_const) hn).add
      continuous_const).mul hw)).aestronglyMeasurable
  obtain ⟨hi, hh⟩ := integrable_hasSum_integral_of_translates
    (u := fun t ↦ F (s t) * w (s t)) (a := fun _ ↦ 0) (b := fun i ↦ (p i).im)
    hfm (hs.mul_right (C * (1+a⁻¹) * 2)) hg (by
      intro i
      filter_upwards with t
      have ht := norm_partialFraction_mul_le hq (hp i) ha (hd i t) hC (hb (s t) (by simp [s]))
      rw [show (s t).im = t by simp [s]] at ht
      simp only [f, g, sub_zero, norm_mul (c i)]
      exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring))
    (fun t ↦ by simpa only [f, mul_assoc] using (hF (s t) (by simp [s])).mul_right (w (s t)))
  refine ⟨hi, ?_⟩
  simp only [VerticalIntegral'_eq_integral]
  refine (hh.mul_left _).congr_fun fun i ↦ ?_
  simp only [f, s, integral_const_mul]
  ring

end Complex
