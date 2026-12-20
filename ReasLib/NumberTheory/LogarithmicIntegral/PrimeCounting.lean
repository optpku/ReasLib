/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Architect
import ReasLib.NumberTheory.LogarithmicIntegral.Basic
import ReasLib.NumberTheory.PrimeAsymptotics

/-!
# The prime-counting function and the logarithmic integral

Subtracting the integration-by-parts identity for Li from Abel summation
for the prime-counting function isolates the error in Chebyshev's theta.
The resulting estimate treats the two signs of the error simultaneously.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Chebyshev

theorem Li.eq_sub_add_integral {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / log x - 2 / log 2 + ∫ t in Icc 2 x, 1 / log t ^ 2 := by
  have h := integral_one_div_log_pow 1 (a := 2) (b := x) (by norm_num) (by linarith)
  simpa only [Li, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx,
    pow_one, Nat.cast_one, one_mul] using h

namespace Chebyshev

private theorem theta_error_eq {x : ℝ} (hx : 2 ≤ x) :
    (θ x - x) / (x * log x ^ 2) = θ x / (x * log x ^ 2) - 1 / log x ^ 2 := by
  rw [sub_div, ← div_div x x, div_self (by linarith : x ≠ 0)]

theorem integrableOn_theta_error {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (θ t - t) / (t * log t ^ 2)) (Icc 2 x) volume := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
    (intervalIntegrable_one_div_log_pow 2 (by norm_num) (by linarith))
  exact IntegrableOn.congr_fun ((integrableOn_theta_div_id_mul_log_sq x).sub' h)
    (fun _ ht ↦ (theta_error_eq ht.1).symm) measurableSet_Icc

@[blueprint
  "pi-error-identity"
  (title := "Integral identity for pi - Li")
  (statement := /-- If $x \geq 2$, then
$$\pi(x) - \textrm{Li}(x) = \frac{\theta(x) - x}{\log x} + \frac{2}{\log 2} + \int_{2}^{x} \frac{\theta(t) -t}{t \log^{2}t}\, dt.$$ -/)
  (proof := /-- Follows from Sublemma \ref{rs-417} and the fundamental theorem of calculus. -/)
  (latexEnv := "lemma")
  (discussion := 986)]
theorem primeCounting_sub_Li {x : ℝ} (hx : 2 ≤ x) :
    pi x - Li x = (θ x - x) / log x + 2 / log 2 +
      ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
    (intervalIntegrable_one_div_log_pow 2 (by norm_num) (by linarith))
  have hi : (∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2)) =
      (∫ t in Icc 2 x, θ t / (t * log t ^ 2)) - (∫ t in Icc 2 x, 1 / log t ^ 2) := by
    rw [← integral_sub (integrableOn_theta_div_id_mul_log_sq x) h]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ theta_error_eq ht.1
  rw [hi, _root_.pi, primeCounting_eq_theta_div_log_add_integral hx, Li.eq_sub_add_integral hx,
    intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc, sub_div]
  ring

/-- A weighted error estimate for theta gives both sides of a bound for pi.
The input only needs to hold on the interval of integration. -/
theorem abs_primeCounting_sub_le {x : ℝ} (hx : 2 ≤ x) {a : ℝ → ℝ} {k : ℕ}
    (hθ : ∀ t ∈ Icc 2 x, |θ t - t| * log t ^ k ≤ t * a t)
    (ha : IntegrableOn (fun t ↦ a t / log t ^ (k + 2)) (Icc 2 x) volume) :
    |pi x - (x / log x + ∫ t in Icc 2 x, 1 / log t ^ 2)| ≤
      a x * x / log x ^ (k + 1) + ∫ t in Icc 2 x, a t / log t ^ (k + 2) := by
  have hl : 0 < log x := log_pos (by linarith)
  have he : pi x - (x / log x + ∫ t in Icc 2 x, 1 / log t ^ 2) =
      (θ x - x) / log x + ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) := by
    have h := primeCounting_sub_Li hx
    rw [Li.eq_sub_add_integral hx] at h
    linarith only [h]
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hl, mul_comm (a x), pow_succ]
    exact (le_div_iff₀ (mul_pos (pow_pos hl _) hl)).mpr
      (by rw [mul_comm (log x ^ k), ← mul_assoc, div_mul_cancel₀ _ hl.ne']
          exact hθ x (right_mem_Icc.mpr hx))
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (integrableOn_theta_error hx).norm ha measurableSet_Icc ?_)
    intro t ht
    have ht₁ : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
    have ht₀ := zero_lt_one.trans ht₁
    have hlt := log_pos ht₁
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * log t ^ 2),
      pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (|θ t - t| * log t ^ k) * log t ^ 2 := by ring
      _ ≤ (t * a t) * log t ^ 2 := mul_le_mul_of_nonneg_right (hθ t ht) (sq_nonneg _)
      _ = _ := by ring

end Chebyshev

theorem Real.tendsto_div_log_atTop : Tendsto (fun x : ℝ ↦ x / log x) atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ log x / x) atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

theorem Li.isEquivalent : Li ~[atTop] fun x ↦ x / log x := by
  have h : (fun x ↦ ∫ t in 2..x, 1 / log t ^ 2) =o[atTop] fun x ↦ x / log x := by
    refine Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO ?_
    refine isLittleO_iff_tendsto' (by simp) |>.mpr ?_
    refine Tendsto.congr' (f₁ := fun x ↦ (log x)⁻¹) ?_ tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 0] with x _
    field
  refine ((IsEquivalent.refl.add_isLittleO h).add_const_of_norm_tendsto_atTop
    (c := -(2 / log 2)) (tendsto_atTop_mono (fun x ↦ Real.le_norm_self _) tendsto_div_log_atTop)).congr_left ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  simp only [Pi.add_apply, Li.eq_sub_add_integral hx, intervalIntegral.integral_of_le hx,
    integral_Icc_eq_integral_Ioc]
  ring

/-- Abel summation for the full prime set controls the discrepancy for every
subset. Each term in the difference is `1 - log p / log x ≥ 0`. -/
theorem Chebyshev.primeCounting_isEquivalent_of_theta
    (P : ℕ → Prop) [DecidablePred P] {c : ℝ} (hc : c ≠ 0)
    (hθ : (fun x : ℝ ↦ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter P, log p) ~[atTop]
      fun x ↦ x * c) :
    (fun x : ℝ ↦ (((Nat.primesLE ⌊x⌋₊).filter P).card : ℝ)) ~[atTop]
      fun x ↦ x * c / log x := by
  let e (x : ℝ) (s : Finset ℕ) := (s.card : ℝ) - (∑ p ∈ s, log p) / log x
  have he : (fun x : ℝ ↦ e x ((Nat.primesLE ⌊x⌋₊).filter P)) =O[atTop]
      (fun x : ℝ ↦ ∫ t in 2..x, θ t / (t * log t ^ 2)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hδ : ∀ s : Finset ℕ, e x s = ∑ p ∈ s, (1 - log p / log x) := by
      intro s
      simp [e, Finset.sum_sub_distrib, Finset.sum_div]
    have hpos (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) : 0 ≤ 1 - log p / log x := by
      have hx' : 1 < x := one_lt_two.trans_le hx
      refine sub_nonneg.mpr ((div_le_one (log_pos hx')).mpr (log_le_log ?_ ?_))
      · exact Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      · exact (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans
          (Nat.floor_le (zero_lt_one.trans hx').le)
    have hi := sub_eq_iff_eq_add'.mpr (primeCounting_eq_theta_div_log_add_integral hx)
    rw [← Nat.primesLE_card_eq_primeCounting, theta_eq_sum_primesLE] at hi
    change e x (Nat.primesLE ⌊x⌋₊) = _ at hi
    rw [one_mul, ← hi, hδ, hδ,
      Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun p hp ↦ hpos p
        (Finset.mem_filter.mp hp).1)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ ↦ hpos p hp)).trans (le_norm_self _)
  have he' := he.trans_isLittleO integral_theta_div_log_sq_isLittleO
  have he'' : (fun x : ℝ ↦ e x ((Nat.primesLE ⌊x⌋₊).filter P)) =o[atTop]
      (fun x ↦ x * c / log x) := by
    simpa only [← mul_div_assoc, mul_comm _ c] using he'.const_mul_right hc
  refine ((hθ.div (IsEquivalent.refl (u := log))).add_isLittleO he'').congr_left ?_
  exact Eventually.of_forall fun x ↦ by simp [e]
