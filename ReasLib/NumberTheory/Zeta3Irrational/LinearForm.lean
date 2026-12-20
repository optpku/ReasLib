/-
Source: https://github.com/ahhwuhu/zeta_3_irrational
-/

import ReasLib.NumberTheory.Zeta3Irrational.Integral
import ReasLib.NumberTheory.Chebyshev.Lcm

open scoped Nat
open BigOperators

lemma J_rr_linear (r : ℕ) :
    ∃ a : ℤ, J r r = 2 * ∑' n : ℕ , 1 / ((n : ℝ) + 1) ^ 3 - a / (Nat.lcmUpto r) ^ 3 := by
  if h : r = 0 then
    rw [h, zeta_3]; use 0; simp
  else
    rw [J_rr]
    simp only [sub_right_inj]
    simp_rw [eq_div_iff (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero r)) : (Nat.lcmUpto r : ℝ) ^ 3 ≠ 0), Finset.mul_sum, Finset.sum_mul]
    use ∑ i ∈ Finset.Icc 1 r, 2 * ↑(Nat.lcmUpto r) ^ 3 / ↑i ^ 3
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_assoc]
    nth_rewrite 2 [mul_comm]
    rw [mul_one_div, Int.cast_div]
    · simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast, mul_div_assoc']
    · apply Dvd.dvd.mul_left
      norm_cast
      exact pow_dvd_pow_of_dvd (Nat.dvd_lcmUpto (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2) 3
    · simp_all only [Finset.mem_Icc, Int.cast_pow, Int.cast_natCast, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, Nat.cast_eq_zero]
      linarith

lemma Icc_diff_Icc {r s : ℕ} (_ : r > s) (_ : ¬s = 0) : Finset.Icc 1 r \ Finset.Icc 1 s = Finset.Icc (s + 1) r := by
  ext x
  constructor
  · intro hx
    simp_all only [gt_iff_lt, Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le, and_true]
    exact LT.lt.nat_succ_le (hx.2 hx.1.1)
  · intro hx
    simp_all only [gt_iff_lt, Finset.mem_Icc, Finset.mem_sdiff, and_true, not_and, not_le]
    constructor
    · linarith
    · intro
      linarith

lemma one_div_sum_eq {r s : ℕ} (h : r > s) :
    ∑ m ∈ Finset.Icc 1 r, (1 / m ^ 2 : ℝ) - ∑ m ∈ Finset.Icc 1 s, (1 / m ^ 2 : ℝ) =
    ∑ m ∈ Finset.Icc 1 (r - s), (1 / (s + m) ^ 2 : ℝ) := by
  rw [← Finset.sum_sdiff_eq_sub]
  · if h1 : s = 0 then
      simp_all
    else
      simp_rw [← Nat.cast_add]
      rw [Icc_diff_Icc h h1, ← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc]
      simp only [Nat.succ_eq_succ, Nat.succ_eq_add_one]
      rw [Finset.sum_Ico_add (f := fun (x : ℕ) => 1 / ((x ^ 2) : ℝ)) (c := s),
        add_comm, show r - s + 1 + s = r + 1 by omega]
  · exact Finset.Icc_subset_Icc_right (LT.lt.le (gt_iff_lt.1 h))

lemma J_rs_linear {r s : ℕ} (h : r > s) : ∃ a : ℤ, J r s = a / (Nat.lcmUpto r) ^ 3 := by
  rw [J_rs (by linarith)]
  simp_rw [eq_div_iff (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero r)) : (Nat.lcmUpto r : ℝ) ^ 3 ≠ 0), one_div_sum_eq h]
  use (∑ m ∈ Finset.Icc 1 (r - s), (Nat.lcmUpto r) ^ 2 / (s + m) ^ 2 *
    (Nat.lcmUpto r) / (r - s))
  rw [Finset.sum_div, Finset.sum_mul, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show 3 = 1 + 2 by omega, pow_add, pow_one, mul_comm, mul_assoc, mul_div_assoc', mul_one_div,
    mul_div_assoc', mul_comm, ← mul_div_assoc', Int.cast_div]
  · rw [Int.cast_mul, Int.cast_div]
    · simp_all only [gt_iff_lt, Finset.mem_Icc, Int.cast_pow, Int.cast_natCast, Int.cast_add,
      Int.cast_sub]
      rw [mul_div_assoc']
    · norm_cast
      rw [Finset.mem_Icc] at hi
      exact pow_dvd_pow_of_dvd (Nat.dvd_lcmUpto (by omega) (by omega)) 2
    · simp_all only [gt_iff_lt, Finset.mem_Icc, Int.cast_pow, Int.cast_add, Int.cast_natCast,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
      rw [← Nat.cast_add]
      norm_cast; omega
  · apply Dvd.dvd.mul_left
    rw [← Nat.cast_sub (by linarith)]
    norm_cast
    exact Nat.dvd_lcmUpto (by omega) (by omega)
  · simp_all only [gt_iff_lt, Finset.mem_Icc, Int.cast_sub, Int.cast_natCast]
    rw [← Nat.cast_sub (by linarith)]
    norm_cast; linarith

lemma multi_integral_sum_comm (c : ℕ → ℤ) : ∫ (x : ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
    ∑ x_1 ∈ Finset.range (n + 1), ∑ x_2 ∈ Finset.range (n + 1),
    -(x.1 * x.2).log / (1 - x.1 * x.2) * ↑(c x_1) * x.1 ^ x_1 * ↑(c x_2) * x.2 ^ x_2
    = ∑ x_1 ∈ Finset.range (n + 1), ∑ x_2 ∈ Finset.range (n + 1),  ∫ (x : ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
    -(x.1 * x.2).log / (1 - x.1 * x.2) * ↑(c x_1) * x.1 ^ x_1 * ↑(c x_2) * x.2 ^ x_2 := by
    symm
    calc
    _ = ∑ x_1 ∈ Finset.range (n + 1), ∫ (x : ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, ∑ x_2 ∈ Finset.range (n + 1),
    -(x.1 * x.2).log / (1 - x.1 * x.2) * ↑(c x_1) * x.1 ^ x_1 * ↑(c x_2) * x.2 ^ x_2 := by
      congr! 1 with a _
      rw [← MeasureTheory.integral_finsetSum]
      intro i _
      have h : (fun (x : ℝ × ℝ) ↦ -Real.log (x.1 * x.2) / (1 - x.1 * x.2) * ↑(c a) * x.1 ^ a *
        ↑(c i) * x.2 ^ i) = (fun x ↦ -Real.log (x.1 * x.2) / (1 - x.1 * x.2) * x.1 ^ a * x.2 ^ i * (↑(c i) * ↑(c a))) := by
        ext x; ring
      rw [h]
      apply MeasureTheory.Integrable.mul_const
      exact integrableOn_J_rs a i
    _ = ∫ (x : ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, ∑ x_1 ∈ Finset.range (n + 1), ∑ x_2 ∈ Finset.range (n + 1),
    -(x.1 * x.2).log / (1 - x.1 * x.2) * ↑(c x_1) * x.1 ^ x_1 * ↑(c x_2) * x.2 ^ x_2 := by
      rw [← MeasureTheory.integral_finsetSum]
      intro i _
      apply MeasureTheory.integrable_finsetSum
      intro j _
      have h : (fun (x : ℝ × ℝ) ↦ -Real.log (x.1 * x.2) / (1 - x.1 * x.2) * ↑(c i) * x.1 ^ i *
        ↑(c j) * x.2 ^ j) = (fun x ↦ -Real.log (x.1 * x.2) / (1 - x.1 * x.2) * x.1 ^ i * x.2 ^ j * (↑(c i) * ↑(c j))) := by
        ext x; ring
      rw [h]
      apply MeasureTheory.Integrable.mul_const
      exact integrableOn_J_rs i j

lemma multi_integral_mul_const (c d : ℕ) (p q : ℝ): ∫ (x : ℝ × ℝ) in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
     -(x.1 * x.2).log / (1 - x.1 * x.2) * p * x.1 ^ c * q * x.2 ^ d = p * q * J c d := by
  simp only [J]
  symm
  rw [mul_comm, ← smul_eq_mul, ← integral_smul_const]
  apply MeasureTheory.setIntegral_congr_fun (by measurability)
  intro x _
  simp only [smul_eq_mul]
  ring

/-- Clearing the denominator at any common upper bound gives a linear form
in 1 and the real zeta sum. The same common denominator then works in sums. -/
theorem J_mul_lcmUpto_mem_span {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    (Nat.lcmUpto n : ℝ) ^ 3 * J r s ∈
      Submodule.span ℤ ({1, ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3} : Set ℝ) := by
  wlog h : s ≤ r generalizing r s
  · rw [J_rs_symm]
    exact this hs hr (by omega)
  obtain ⟨k, hk⟩ := pow_dvd_pow_of_dvd (Nat.lcmUpto_dvd_lcmUpto hr) 3
  have hcast : (Nat.lcmUpto n : ℝ) ^ 3 = (Nat.lcmUpto r : ℝ) ^ 3 * k := by
    exact_mod_cast hk
  have hd : (Nat.lcmUpto r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero r)
  rcases h.eq_or_lt with rfl | h
  · obtain ⟨a, ha⟩ := J_rr_linear s
    refine Submodule.mem_span_pair.mpr ⟨-(k : ℤ) * a, 2 * (Nat.lcmUpto n : ℤ) ^ 3, ?_⟩
    rw [ha, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [hcast]
    field_simp
    ring
  · obtain ⟨a, ha⟩ := J_rs_linear h
    refine Submodule.mem_span_pair.mpr ⟨(k : ℤ) * a, 0, ?_⟩
    rw [ha, hcast, zero_smul, add_zero, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast]
    field_simp
