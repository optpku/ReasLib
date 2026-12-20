/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ReasLib.Analysis.SumIntegralComparisons

/-!
# Log-Cauchy weights

The density is antitone for every scale of absolute value at most one.
Its integral and the estimate for coefficients with linearly bounded
partial sums are uniform under multiplicative translation.
-/

public section

open MeasureTheory Set

namespace Real
variable {b x : ℝ}

theorem antitoneOn_inv_mul_one_add_log_sq (hb : |b| ≤ 1) :
    AntitoneOn (fun t : ℝ ↦ (t * (1 + (b * log t) ^ 2))⁻¹) (Ioi 0) := by
  let f (t : ℝ) := t * (1 + (b * log t) ^ 2)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((b * (log t + 1)) ^ 2 + (1 - b ^ 2)) t := by
    convert (hasDerivAt_id' t).mul ((((Real.hasDerivAt_log ht.ne').const_mul b).pow 2).const_add 1)
      using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hmono : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t _
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h
    exact add_nonneg (sq_nonneg _) (by linarith)
  intro t ht u hu htu
  exact inv_anti₀ (by change 0 < f t; unfold f; have : 0 < t := ht; positivity)
    (hmono ht hu htu)

theorem integrableOn_log_cauchy (hb : b ≠ 0) (hx : 0 < x) :
    IntegrableOn (fun t ↦ (t * (1 + (b * log (t / x)) ^ 2))⁻¹) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff
    (fun t ↦ (t * (1 + (b * log t) ^ 2))⁻¹) 0 (inv_pos.mpr hx)).mpr
    (by simpa only [mul_zero] using integrableOn_Ioi_zero_inv_mul_one_add_log_sq hb)
  unfold IntegrableOn
  convert! hi.const_mul x⁻¹ using 1
  ext t
  rw [div_eq_inv_mul]
  field_simp

theorem integral_log_cauchy (b : ℝ) (hx : 0 < x) :
    ∫ t in Ioi 0, (t * (1 + (b * log (t / x)) ^ 2))⁻¹ = π / |b| := by
  let f (t : ℝ) := (t * (1 + (b * log t) ^ 2))⁻¹
  have he (t : ℝ) : (t * (1 + (b * log (t / x)) ^ 2))⁻¹ = x⁻¹ * f (x⁻¹ * t) := by
    unfold f
    rw [div_eq_inv_mul]
    field_simp
  simp_rw [he, integral_const_mul, integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hx),
    smul_eq_mul, inv_inv, mul_zero, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  exact integral_Ioi_zero_inv_mul_one_add_log_sq b

/-- A uniform bound for the log-Cauchy test against a sequence of nonnegative
coefficients whose partial sums grow at most linearly. -/
theorem summable_div_mul_log_cauchy_of_sum_range_le
    {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ C * n)
    (hb : |b| ≤ 1) (hb' : b ≠ 0) (hx : 0 < x) :
    Summable (fun i : ℕ ↦ a i / i * (1 + (b * log (i / x)) ^ 2)⁻¹) ∧
      ∑' i : ℕ, a i / i * (1 + (b * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + π / |b|) := by
  let φ (t : ℝ) := (t * (1 + (b * log (t / x)) ^ 2))⁻¹
  have hmono : AntitoneOn φ (Ioi 0) := by
    intro s hs t ht hst
    have hs' : 0 < s := hs
    have ht' : 0 < t := ht
    have hh := antitoneOn_inv_mul_one_add_log_sq hb
      (mem_Ioi.mpr (div_pos hs' hx)) (mem_Ioi.mpr (div_pos ht' hx))
      (div_le_div_of_nonneg_right hst hx.le)
    unfold φ
    convert mul_le_mul_of_nonneg_left hh (inv_pos.mpr hx).le using 1 <;> field_simp
  have hn (t) (ht : 0 ≤ t) : 0 ≤ φ t := by unfold φ; positivity
  obtain ⟨hs, ht⟩ := hmono.summable_mul_of_sum_range_le (integrableOn_log_cauchy hb' hx) hn ha h
  have he (i : ℕ) : a i * φ i = a i / i * (1 + (b * log (i / x)) ^ 2)⁻¹ := by
    simp [φ, div_eq_mul_inv, mul_comm, mul_assoc]
  simp_rw [he] at hs ht
  refine ⟨hs, ht.trans ?_⟩
  have hC : 0 ≤ C := (ha 0).trans (by simpa using h 1)
  apply mul_le_mul_of_nonneg_left _ hC
  rw [show (∫ t in Ioi 0, φ t) = _ from integral_log_cauchy b hx]
  apply add_le_add_left
  simp only [φ, zero_mul, inv_zero, max_le_iff, zero_le_one, true_and, one_mul]
  apply inv_le_one_of_one_le₀
  simp; positivity

end Real
