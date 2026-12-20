/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.Analysis.Convolution.ProductMollifier
import ReasLib.StatisticalLearning.GaussianSobolevDense.Defs

/-!
# Lipschitz properties of product mollification

At every positive scale `ε`, product mollification preserves the Lipschitz bound `L`
and bounds the operator norm of the Fréchet derivative by `L`. The pointwise error
is bounded by `L` times the kernel's first absolute moment, hence by
`L * ε * Real.sqrt n`.

For smoothness, apply `GaussianSobolev.mollify_smooth` using local integrability
from Lipschitz continuity. For pointwise convergence as the scale tends to zero
from above, apply `GaussianSobolev.mollify_tendsto_pointwise` using continuity.
These results give smooth approximations with the original Lipschitz bound
for passing Gaussian Poincaré and logarithmic Sobolev estimates to the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution

namespace GaussianSobolev

variable {n : ℕ}

/-- For continuous `f` and positive scale `ε`, the product of `y ↦ f (x - y)`
and the compactly supported product kernel is volume-integrable. -/
private lemma mollify_integrand_integrable {f : E n → ℝ} (hf_cont : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (x : E n) :
    Integrable (fun y => f (x - y) * stdMollifierPi n ε y) volume := by
  have hf_sub_cont : Continuous (fun y => f (x - y)) := hf_cont.comp (continuous_sub_left x)
  have hprod_cont : Continuous (fun y => f (x - y) * stdMollifierPi n ε y) :=
    hf_sub_cont.mul (stdMollifierPi_contDiff hε).continuous
  have hprod_supp : HasCompactSupport (fun y => f (x - y) * stdMollifierPi n ε y) :=
    (stdMollifierPi_hasCompactSupport hε).mul_left
  exact hprod_cont.integrable_of_hasCompactSupport hprod_supp

/-! ### Lipschitz Preservation under Mollification -/

/-- At positive scale, product mollification of an `L`-Lipschitz function is
`L`-Lipschitz. -/
lemma mollify_lipschitzWith {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hf : LipschitzWith L f) : LipschitzWith L (mollify ε f) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    -- mollify ε f x - mollify ε f y = ∫ [f(x-z) - f(y-z)] ρ_ε(z) dz
    simp only [mollify]
    -- |∫ [f(x-z) - f(y-z)] ρ_ε(z) dz| ≤ ∫ |f(x-z) - f(y-z)| ρ_ε(z) dz
    calc dist (∫ z, f (x - z) * stdMollifierPi n ε z) (∫ z, f (y - z) * stdMollifierPi n ε z)
        = ‖(∫ z, f (x - z) * stdMollifierPi n ε z) - (∫ z, f (y - z) * stdMollifierPi n ε z)‖ := by
          rw [dist_eq_norm]
      _ = ‖∫ z, f (x - z) * stdMollifierPi n ε z - f (y - z) * stdMollifierPi n ε z‖ := by
          rw [integral_sub (mollify_integrand_integrable hf.continuous hε x)
              (mollify_integrand_integrable hf.continuous hε y)]
      _ = ‖∫ z, (f (x - z) - f (y - z)) * stdMollifierPi n ε z‖ := by
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          ring
      _ ≤ ∫ z, ‖(f (x - z) - f (y - z)) * stdMollifierPi n ε z‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z, |f (x - z) - f (y - z)| * stdMollifierPi n ε z := by
          congr 1; funext z
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdMollifierPi_nonneg ε hε z)]
      _ ≤ ∫ z, (L : ℝ) * dist x y * stdMollifierPi n ε z := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (stdMollifierPi_nonneg ε hε z)
          · exact (integrable_of_integral_eq_one (stdMollifierPi_integral_eq_one hε)).const_mul
              ((L : ℝ) * dist x y)
          · apply ae_of_all _
            intro z
            have h_lip : dist (f (x - z)) (f (y - z)) ≤ L * dist (x - z) (y - z) :=
              hf.dist_le_mul (x - z) (y - z)
            have h_eq : dist (x - z) (y - z) = dist x y := by
              simp only [dist_eq_norm]
              congr 1
              abel
            rw [h_eq] at h_lip
            calc |f (x - z) - f (y - z)| * stdMollifierPi n ε z
                = dist (f (x - z)) (f (y - z)) * stdMollifierPi n ε z := by
                  rw [Real.dist_eq]
              _ ≤ (L : ℝ) * dist x y * stdMollifierPi n ε z := by
                  apply mul_le_mul_of_nonneg_right h_lip (stdMollifierPi_nonneg ε hε z)
      _ = (L : ℝ) * dist x y * ∫ z, stdMollifierPi n ε z := by
          rw [MeasureTheory.integral_const_mul]
      _ = (L : ℝ) * dist x y := by
          rw [stdMollifierPi_integral_eq_one hε, mul_one]

/-- At positive scale, the Fréchet derivative of the product mollification of an
`L`-Lipschitz function has operator norm at most `L` at every point. -/
lemma sup_norm_fderiv_le_of_mollify_lipschitz {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    ‖fderiv ℝ (mollify ε f) x‖ ≤ L := by
  -- mollify ε f is L-Lipschitz
  have h_lip : LipschitzWith L (mollify ε f) := mollify_lipschitzWith hε hf
  -- Lipschitz constant bounds gradient
  exact norm_fderiv_le_of_lipschitz ℝ h_lip

/-! ### Quantitative Convergence Rate -/

/-- At positive scale, the pointwise error of product mollification of an
`L`-Lipschitz function is at most `L` times the kernel’s first absolute moment. -/
theorem mollify_dist_le_of_lipschitz {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    dist (mollify ε f x) (f x) ≤ L * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := by
  -- f_ε(x) - f(x) = ∫ [f(x-z) - f(x)] ρ_ε(z) dz  (using ∫ρ_ε = 1)
  have h_int_one := stdMollifierPi_integral_eq_one (n := n) hε
  rw [dist_eq_norm]
  -- Unfold mollify and work with the explicit integral
  show ‖mollify ε f x - f x‖ ≤ _
  simp only [mollify]
  calc ‖(∫ y, f (x - y) * stdMollifierPi n ε y) - f x‖
      = ‖(∫ z, f (x - z) * stdMollifierPi n ε z) - f x * ∫ z, stdMollifierPi n ε z‖ := by
        rw [h_int_one, mul_one]
    _ = ‖(∫ z, f (x - z) * stdMollifierPi n ε z) - ∫ z, f x * stdMollifierPi n ε z‖ := by
        rw [MeasureTheory.integral_const_mul]
    _ = ‖∫ z, (f (x - z) - f x) * stdMollifierPi n ε z‖ := by
        rw [← integral_sub (mollify_integrand_integrable hf.continuous hε x)
            ((integrable_of_integral_eq_one (stdMollifierPi_integral_eq_one (n := n) hε)).const_mul
              (f x))]
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        ring
    _ ≤ ∫ z, ‖(f (x - z) - f x) * stdMollifierPi n ε z‖ := norm_integral_le_integral_norm _
    _ = ∫ z, |f (x - z) - f x| * stdMollifierPi n ε z := by
        congr 1; funext z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdMollifierPi_nonneg ε hε z)]
    _ ≤ ∫ z, (L : ℝ) * (‖z‖ * stdMollifierPi n ε z) := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (stdMollifierPi_nonneg ε hε z)
        · exact Integrable.const_mul (integrable_norm_mul_stdMollifierPi hε) L
        · apply ae_of_all _
          intro z
          have h_lip : dist (f (x - z)) (f x) ≤ L * dist (x - z) x := hf.dist_le_mul (x - z) x
          simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h_lip
          calc |f (x - z) - f x| * stdMollifierPi n ε z
              = dist (f (x - z)) (f x) * stdMollifierPi n ε z := by rw [Real.dist_eq]
            _ ≤ (L : ℝ) * ‖z‖ * stdMollifierPi n ε z := by
                apply mul_le_mul_of_nonneg_right h_lip (stdMollifierPi_nonneg ε hε z)
            _ = (L : ℝ) * (‖z‖ * stdMollifierPi n ε z) := by ring
    _ = (L : ℝ) * ∫ z, ‖z‖ * stdMollifierPi n ε z := by
        rw [MeasureTheory.integral_const_mul]

/-- For an `L`-Lipschitz function, the pointwise error of product mollification
at positive scale `ε` is at most `L * ε * Real.sqrt n`, by the first absolute
moment bound. -/
theorem mollify_dist_le_of_lipschitz' {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    dist (mollify ε f x) (f x) ≤ L * ε * Real.sqrt n := by
  calc dist (mollify ε f x) (f x)
      ≤ L * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := mollify_dist_le_of_lipschitz hε hf x
    _ ≤ L * (ε * Real.sqrt n) := by
        apply mul_le_mul_of_nonneg_left (integral_norm_mul_stdMollifierPi_le hε)
        exact NNReal.coe_nonneg L
    _ = L * ε * Real.sqrt n := by ring

/-- For an `L`-Lipschitz function, the absolute value of its product mollification
at scale `0 < ε ≤ 1` is bounded by `|f 0| + L * Real.sqrt n + L * ‖x‖`. -/
lemma mollify_linear_growth {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : LipschitzWith L f) (x : E n) :
    |mollify ε f x| ≤ |f 0| + L * Real.sqrt n + L * ‖x‖ := by
  have h_lip := mollify_lipschitzWith hε hf
  have h1 : dist (mollify ε f x) (mollify ε f 0) ≤ L * dist x 0 := h_lip.dist_le_mul x 0
  simp only [dist_zero_right] at h1
  rw [dist_eq_norm] at h1
  have h2 : dist (mollify ε f 0) (f 0) ≤ L * ε * Real.sqrt n :=
    mollify_dist_le_of_lipschitz' hε hf 0
  have h3 : L * ε * Real.sqrt n ≤ L * Real.sqrt n := by
    calc L * ε * Real.sqrt n = L * Real.sqrt n * ε := by ring
      _ ≤ L * Real.sqrt n * 1 := by apply mul_le_mul_of_nonneg_left hε1; positivity
      _ = L * Real.sqrt n := by ring
  have h4 : |mollify ε f 0 - f 0| ≤ L * Real.sqrt n := by
    calc |mollify ε f 0 - f 0| = dist (mollify ε f 0) (f 0) := by rw [Real.dist_eq]
      _ ≤ L * ε * Real.sqrt n := h2
      _ ≤ L * Real.sqrt n := h3
  calc |mollify ε f x| = |mollify ε f x - mollify ε f 0 + (mollify ε f 0 - f 0) + f 0| := by ring_nf
    _ ≤ |mollify ε f x - mollify ε f 0| + |mollify ε f 0 - f 0| + |f 0| := by
        calc |mollify ε f x - mollify ε f 0 + (mollify ε f 0 - f 0) + f 0|
            ≤ |mollify ε f x - mollify ε f 0 + (mollify ε f 0 - f 0)| + |f 0| := abs_add_le _ _
          _ ≤ |mollify ε f x - mollify ε f 0| + |mollify ε f 0 - f 0| + |f 0| := by
              linarith [abs_add_le (mollify ε f x - mollify ε f 0) (mollify ε f 0 - f 0)]
    _ ≤ L * ‖x‖ + L * Real.sqrt n + |f 0| := by
        rw [Real.norm_eq_abs] at h1
        linarith [h1, h4]
    _ = |f 0| + L * Real.sqrt n + L * ‖x‖ := by ring

end GaussianSobolev
