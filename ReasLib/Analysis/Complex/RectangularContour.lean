/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.RectangularContour.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A truncated vertical contour with reflection symmetry

One displacement of a vertical line leaves a truncated vertical integral,
two horizontal edges and two tails. Reflection across the real axis reduces
the estimate to the top edge and the upper tail.
-/

open Complex ComplexConjugate Real MeasureTheory Set

/-- Estimate the difference between a normalized vertical integral and
the normalized integral over the enclosed rectangle. This requires only
integrability on the starting line and reflection symmetry. -/
theorem norm_verticalIntegral'_sub_rectangleIntegral'_le
    {f : ℂ → ℂ} {b : ℝ} (a T : ℝ)
    (hi : Integrable fun t : ℝ ↦ f (b + t * I))
    (hs : ∀ z, f (conj z) = conj (f z)) :
    ‖VerticalIntegral' f b - RectangleIntegral' f (a - T * I) (b + T * I)‖ ≤
      2 * ‖∫ t : ℝ in Ici T, f (b + t * I)‖ +
      2 * ‖HIntegral f a b T‖ + ‖∫ t in -T..T, f (a + t * I)‖ := by
  have ht : conj (∫ t : ℝ in Iic (-T), f (b + t * I)) = ∫ t : ℝ in Ici T, f (b + t * I) := by
    rw [← integral_conj, ← integral_comp_neg_Ioi, integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp [← hs]
  have he : conj (HIntegral f a b (-T)) = HIntegral f a b T := by
    rw [HIntegral, HIntegral, intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, RCLike.conj_smul, ← integral_conj]
    congr 1
    apply setIntegral_congr_fun measurableSet_uIoc
    intro t _
    simp [← hs]
  have hπ : ‖1 / (2 * (π : ℂ) * I)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_mul, norm_I, mul_one,
      Complex.norm_ofNat, norm_real, Real.norm_of_nonneg pi_pos.le, one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have eq : VerticalIntegral f b - RectangleIntegral f (a - T * I) (b + T * I) =
      (I • (∫ t : ℝ in Iic (-T), f (b + t * I)) +
        I • (∫ t : ℝ in Ici T, f (b + t * I))) +
      (HIntegral f a b T - HIntegral f a b (-T)) + VIntegral f a (-T) T := by
    rw [verticalIntegral_split_three (-T) T hi, RectangleIntegral]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, add_re, add_zero, sub_im, mul_im, zero_sub, add_im, zero_add]
    abel
  rw [VerticalIntegral', RectangleIntegral', ← smul_sub, norm_smul, eq]
  refine (mul_le_of_le_one_left (norm_nonneg _) hπ).trans ?_
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le _ _) (norm_sub_le _ _))
    (le_refl _)).trans ?_
  rw [VIntegral, norm_smul, norm_smul, norm_smul, norm_I, one_mul, one_mul, one_mul,
    ← norm_conj (∫ t : ℝ in Iic (-T), f (b + t * I)), ht,
    ← norm_conj (HIntegral f a b (-T)), he, two_mul, two_mul]

/-- Integrating a reciprocal linear bound over a symmetric interval costs
only a logarithm in the height. -/
theorem intervalIntegral.norm_integral_le_log_of_norm_le_div_one_add_abs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {C T : ℝ}
    (hT : 0 ≤ T) (h : ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ C / (1 + |t|)) :
    ‖∫ t in -T..T, f t‖ ≤ 2 * C * Real.log (1 + T) := by
  let g (t : ℝ) := (1 + |t|)⁻¹
  have hg : Continuous g := Continuous.inv₀ (by fun_prop) (fun x ↦ by positivity)
  have eq : ∫ t in (0 : ℝ)..T, g t = Real.log (1 + T) := by
    calc
      _ = ∫ t in (0 : ℝ)..T, (1 + t)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT] at ht
        simp only [g, abs_of_nonneg ht.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹), add_zero,
          integral_inv_of_pos zero_lt_one (by positivity), div_one]
  have flip : ∫ t in -T..0, g t = ∫ t in (0 : ℝ)..T, g t := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a := 0) (b := T) g).symm
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t ↦ C * g t)
    (neg_le_self hT) (Filter.Eventually.of_forall fun t ht ↦ ?_)
    ((continuous_const.mul hg).intervalIntegrable ..)).trans_eq ?_
  · exact (h t (Ioc_subset_Icc_self ht)).trans_eq (div_eq_mul_inv _ _)
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-T) 0) (hg.intervalIntegrable 0 T), flip, eq]
  ring
