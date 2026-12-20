/-
Source: https://github.com/ahhwuhu/zeta_3_irrational
-/

import ReasLib.NumberTheory.Zeta3Irrational.Integral

open scoped Nat
open BigOperators Polynomial

lemma integral_equality_help (s t : ℝ) (s0 : 0 < s) (s1 : s < 1) (t0 : 0 < t) (t1 : t < 1) :
    ∫ (u : ℝ) in (0)..1, 1 / ((1 - (1 - u) * s) * (1 - (1 - t) * u)) =
    ∫ (u : ℝ) in (0)..1, 1 / (1 - (1 - s) * t) * (s / (1 - (1 - u) * s) + (1 - t) / (1 - (1 - t) * u)) := by
  apply intervalIntegral.integral_congr
  intro u hu
  change 1 / ((1 - (1 - u) * s) * (1 - (1 - t) * u)) =
    1 / (1 - (1 - s) * t) * (s / (1 - (1 - u) * s) + (1 - t) / (1 - (1 - t) * u))
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), Set.mem_Icc] at hu
  have hs : (1 - u) * s ≤ s := by
    simpa using mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith [hu.1]) s0.le
  have ht : (1 - t) * u ≤ 1 - t := by
    simpa using mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr t1.le)
  have hst : (1 - s) * t ≤ 1 - s := by
    simpa using mul_le_mul_of_nonneg_left t1.le (sub_nonneg.mpr s1.le)
  have ha : 0 < 1 - (1 - u) * s := by linarith
  have hb : 0 < 1 - (1 - t) * u := by linarith
  have hc : 0 < 1 - (1 - s) * t := by linarith
  have hsum : s * (1 - (1 - t) * u) + (1 - (1 - u) * s) * (1 - t) =
      1 - (1 - s) * t := by ring
  rw [div_add_div _ _ ha.ne' hb.ne', div_mul_div_comm, one_mul, hsum,
    div_mul_cancel_left₀ hc.ne', one_div]

lemma integral_equality (s t : ℝ) (s0 : 0 < s) (s1 : s < 1) (t0 : 0 < t) (t1 : t < 1) :
    ∫ (u : ℝ) in (0)..1, 1 /(1 - (1 - (1 - s) * t) * u) =
    ∫ (u : ℝ) in (0)..1, 1 /((1 - (1 - u) * s) * (1 - (1 - t) * u)) := by
  rw[← sub_pos] at s1
  obtain h1 := mul_lt_of_lt_one_right s1 t1
  have h2 : (1 - s) * t < 1 := by linarith
  have h3 := integral1 (mul_pos s1 t0) h2
  have eq3 : ∫ (x : ℝ) in (0)..1, s / (1 - (1 - x) * s) = - (1 - s).log := by
    have eq3_1 := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1) (c := 1) (d := 1) (f := fun z ↦ (s / (1 - z * s))) (by norm_num)
    have eq3_2 := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) (c := s) (d := 0) (f := fun z ↦ (1 / (1 - z))) (by positivity)
    have eq3_3 := integral_inv_of_pos (a := 1 - s) (b := 1) s1 (by norm_num)
    have comm1 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) (c := s) (f := fun z ↦ s / (1 - z)) (by positivity)
    have comm2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (c := s) (f := fun z ↦ s / (1 - z)) (by positivity)
    simp only [one_mul, inv_one, mul_one, sub_self, mul_zero, sub_zero, smul_eq_mul] at eq3_1
    simp only [zero_add, one_div, mul_zero, add_zero, mul_one,
      intervalIntegral.integral_comp_sub_left, sub_zero, smul_eq_mul] at eq3_2
    rw [←mul_right_inj' (a := s) (by linarith), ← intervalIntegral.integral_const_mul, ← mul_assoc,
      show s * s⁻¹  = 1 by field_simp, one_mul, eq3_3] at eq3_2
    simp_rw [← div_eq_mul_inv] at eq3_2
    simp only [mul_zero, zero_mul, mul_one, one_mul, smul_eq_mul] at comm1 comm2
    rw [eq3_1, comm1, ← comm2, eq3_2, ← Real.log_inv, ← one_div]
  have eq4 : ∫ (x : ℝ) in (0)..1, (1 - t) / (1 - (1 - t) * x) = - t.log := by
    rw[← sub_pos] at t1
    have eq4_1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (c := 1 - t) (f := fun z ↦ (1 - t) * (1 - z)⁻¹) (by positivity)
    have eq4_2 := intervalIntegral.mul_integral_comp_sub_mul (a := 0) (b := 1 - t) (f := fun x ↦ (x)⁻¹) (c := 1) (d := 1)
    have eq4_3 := integral_inv_of_pos (a := t) (b := 1) t0 (by norm_num)
    simp only [mul_zero, mul_one, smul_eq_mul] at eq4_1
    nth_rewrite 2 [intervalIntegral.integral_const_mul] at eq4_1
    rw[← mul_assoc, show (1 - t)⁻¹ * (1 - t) = 1 by field_simp, one_mul] at eq4_1
    simp_rw [← div_eq_mul_inv] at eq4_1
    rw [eq4_1, ← Real.log_inv, ← one_div, ← eq4_3]
    simp_rw [one_mul, sub_zero, ← sub_add, sub_self, zero_add] at eq4_2
    exact eq4_2
  rw[integral_equality_help , intervalIntegral.integral_const_mul, h3, intervalIntegral.integral_add, eq3, eq4, ← neg_add, ← Real.log_mul]
  · field_simp
  · positivity
  · positivity
  · simp_rw [show ∀ (x : ℝ), s / (1 - (1 - x) * s) = s * 1 / (1 - (1 - x) * s) by intros; simp]
    apply IntervalIntegrable.continuousOn_mul (hg := continuousOn_const)
    apply intervalIntegral.intervalIntegrable_inv
    · intros x hx
      simp only [ge_iff_le, zero_le_one, Set.uIcc_of_le, Set.mem_Icc] at hx
      intro r
      rw [sub_eq_zero] at r
      have ineq3 : (1 - x) * s ≤ 1 * s := by
        apply mul_le_mul <;> linarith
      rw [one_mul] at ineq3
      linarith
    · apply ContinuousOn.sub continuousOn_const
      apply ContinuousOn.mul ?_ continuousOn_const
      apply ContinuousOn.sub continuousOn_const continuousOn_id
  · simp_rw [show ∀ (x : ℝ), (1 - t) / (1 - (1 - t) * x) = (1 - t) * 1 / (1 - (1 - t) * x) by simp]
    apply IntervalIntegrable.continuousOn_mul (hg := continuousOn_const)
    apply intervalIntegral.intervalIntegrable_inv
    · intro x hx
      simp at hx
      intro a
      rw [sub_eq_zero] at a
      have ineq : (1 - t) * x ≤ (1 - t) * 1 := by
        apply mul_le_mul <;> linarith
      rw [mul_one] at ineq
      linarith
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.mul continuousOn_const continuousOn_id
  · exact s0
  · linarith
  · exact t0
  · exact t1
