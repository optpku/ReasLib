/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Count
public import ReasLib.Optimization.Oracle.Orthogonal.Logs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the adaptive support budget to a natural logarithm

The early schedule retains every direction. From block eleven onwards
there are n-11 queries per block. The 66 extra queries available while
the memory fills cover the constant term in the logarithm.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {n d T : ℕ}

private theorem log_adaptive : Real.log (125000/57591) ≤ 0.775 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.775) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_early : Real.log (14*2/(8*1)) ≤ 1.26 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.26) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_four : Real.log (14*31/(8*1)) ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem charges (hn : 49 ≤ n) (hn' : n ≤ 192) :
    ∃ z l : ℝ, 0 < z ∧ Real.sqrt n ≤ z * 1 ∧
      Real.log (z * (9/4 * 1.4563)/(8*0.92)) ≤ l ∧ 55 ≤ (2.475-l)*n := by
  have h : (49:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (n:ℝ) ≤ 192 := by exact_mod_cast hn'
  by_cases h₁ : (n:ℝ) ≤ 64
  · refine ⟨8,1.28,by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩, ?_, by linarith⟩
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.28) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  by_cases h₂ : (n:ℝ) ≤ 100
  · refine ⟨10,1.51,by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩, ?_, by linarith⟩
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.51) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ⟨14,1.85,by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩, ?_, by linarith⟩
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.85) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem early_time (hn : 49 ≤ n) (hl : 5 ≤ d) (hd : d ≤ 11) (ht : capacity 11 n d ≤ T) :
    (n:ℝ) * (1.26 + d*0.694) ≤ T := by
  have h : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (5:ℝ) ≤ d := by exact_mod_cast hl
  have hh : (d:ℝ) ≤ 11 := by exact_mod_cast hd
  have hz := capacity_early (show 11 < n by omega) (show d ≤ 11+1 by omega)
  have ha : 2*(d:ℝ)*n ≤ 2*T + d*(d-1:ℝ) := by
    have hx : 2*d*n ≤ 2*T + d*(d-1) := by omega
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hx
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl')
  have h₂ := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl')
  linarith only [h,hl',ha,h₁,h₂]

private theorem late_time {l : ℝ} (hn : 49 ≤ n) (hd : 11 ≤ d) (ht : capacity 11 n d ≤ T)
    (hl : 55 ≤ (2.475-l)*n) :
    (n:ℝ) * (l + d*0.775) ≤ T := by
  rw [slots_late (by omega) hd] at ht
  have ha : (d:ℝ)*(n-11:ℝ)+66 ≤ T := by
    rw [← Nat.cast_ofNat (n := 11), ← Nat.cast_sub (by omega : 11 ≤ n)]
    exact_mod_cast ht
  have h : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hj : (11:ℝ) ≤ d := by exact_mod_cast hd
  have hx := mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ (0.225:ℝ)*n-11 by linarith)
  linarith only [hx,hl,ha]

variable (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M) (he : 0 < ε)
    (h : Accurate p R M ε T)

include p hr hm he h

theorem Accurate.intermediate (hn : 49 ≤ Fintype.card ι) (hn' : Fintype.card ι ≤ 192)
    (ht : 4 * Fintype.card ι ≤ T) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  have hn₀ : 11 < Fintype.card ι := by omega
  obtain ⟨d,hl,hu⟩ := capacity_count hn₀ T
  by_cases hj : 11 ≤ d
  · obtain ⟨z,l,hz,hy,hc,hd⟩ := charges hn hn'
    have hp := Accurate.adaptive_price p hr hm hn₀ he hu h
    have hb := log_price (a := 1) hm hr he zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hz hy (by rw [mul_one]; exact hp) hc log_adaptive (d := d)
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (late_time hn hj hl hd)
  have hs : Real.sqrt (Fintype.card ι) ≤ 14 * 1 := by
    have hn' : (Fintype.card ι : ℝ) ≤ 192 := by exact_mod_cast hn'
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hp := Accurate.short_price p hr hm hn₀ (show d ≤ 11 by omega) hu h
  have hc : 0 ≤ ε * Real.sqrt (Fintype.card ι) := by positivity
  by_cases h₅ : 5 ≤ d
  · have hp' := hp.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hc)
    have hb := log_price (a := 1) hm hr he zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs (by simpa using hp') log_early log_two (d := d)
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
      (early_time hn h₅ (by omega) hl)
  have hd : 2*(2:ℝ)^d - 1 ≤ 31 := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d ≤ 4 by omega)
    linarith
  have hp' := hp.trans (mul_le_mul_of_nonneg_left hd hc)
  have hb := log_price (a := 1) (b := 1) (d := 0) (r := 0) hm hr he zero_lt_one (by norm_num)
    (by norm_num) zero_lt_one (by norm_num) hs (by simpa using hp') log_four (by simp)
  have hh : 4*(Fintype.card ι:ℝ) ≤ T := by exact_mod_cast ht
  refine le_trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) ?_
  simpa [mul_comm] using hh

end ValueAdversary.Orthogonal
