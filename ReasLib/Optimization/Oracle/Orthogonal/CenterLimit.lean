/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.CenterPrice
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact value queries in intermediate dimensions

The geometric price gives a logarithm whose slope is at most 0.78493.
Three upper estimates on the intercept give an explicit integer budget.
The last six complete blocks are covered separately by the finite plan.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {n d T : ℕ}

/-- A block budget from an affine upper bound on the logarithmic intercept. -/
def lastBlock (n b c : ℕ) :=
  (2800000 + b*n - c*n*n) / (700000 - 21507*n)

/-- This is the first query count not covered by the block estimate alone. -/
def centerLimit (n : ℕ) :=
  (max 6 (max (lastBlock n 50000 1474)
    (max (lastBlock n 84657 2948) (lastBlock n 119314 5896))) + 1) * (n-7) + 28

private theorem lastBlock_le {b c : ℕ} (hn : n ≤ 32) (hd : 7 ≤ d)
    (hj : d ≤ lastBlock n b c) :
    (n:ℝ) * ((c*n-b:ℝ)/100000 + d*0.78493) ≤ (d:ℝ)*(n-7:ℝ) + 28 := by
  have he : 0 < 700000 - 21507*n := by omega
  have hx := (Nat.le_div_iff_mul_le he).mp hj
  have h₁ : 0 < d * (700000 - 21507*n) := Nat.mul_pos (by omega) he
  have h₂ : d*(700000-21507*n) + c*n*n ≤ 2800000 + b*n := by omega
  have hm : (d:ℝ)*(700000 - 21507*n:ℝ) + c*n*n ≤ 2800000 + b*n := by
    rw [show (700000 - 21507*n : ℝ) = ↑(700000 - 21507*n : ℕ) by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl]
    exact_mod_cast h₂
  linarith only [hm]

private theorem intercepts {x : ℝ} (hx : 0 < x) :
    let w := Real.log (Real.sqrt x * (0.97 * 1.41606) / (8*1))
    w ≤ (1474*x-50000)/100000 ∧ w ≤ (2948*x-84657)/100000 ∧
    w ≤ (5896*x-119314)/100000 := by
  let y := Real.sqrt x * (0.97 * 1.41606) / (8*1)
  have hy : 0 < y := by unfold y; positivity
  have hi : y^2 ≤ 0.02948*x := by
    unfold y
    rw [div_pow,mul_pow,Real.sq_sqrt hx.le]
    linarith
  have h₁ := Real.log_le_sub_one_of_pos (pow_pos hy 2)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 2*y^2 by positivity)
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < 2*(2*y^2) by positivity)
  rw [Real.log_mul (by norm_num) (by positivity)] at h₂
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h₃
  rw [Real.log_pow] at h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  change Real.log y ≤ _ ∧ Real.log y ≤ _ ∧ Real.log y ≤ _
  exact ⟨by linarith only [hi,h₁], by linarith only [hi,h₂,Real.log_two_gt_d9],
    by linarith only [hi,h₃,Real.log_two_gt_d9]⟩

private theorem rate_center : Real.log (10000000000/4561516521) ≤ 0.78493 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.78493) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem late (hn : 7 < n) (hu : n ≤ 32) (hd : 7 ≤ d)
    (ht : capacity 7 n d ≤ T) (hl : T < centerLimit n) :
    (n:ℝ)*(Real.log (Real.sqrt n*(0.97*1.41606)/(8*1)) + d*0.78493) ≤ T := by
  rw [capacity_seven hn hd] at ht
  unfold centerLimit at hl
  have hb : d ≤ max (lastBlock n 50000 1474)
      (max (lastBlock n 84657 2948) (lastBlock n 119314 5896)) := by
    by_contra! h
    have hf := Nat.mul_le_mul_right (n-7)
      (Nat.succ_le_of_lt (max_lt (by omega : 6 < d) h))
    exact hl.not_ge ((Nat.add_le_add_right hf 28).trans ht)
  have ht' : (d:ℝ)*(n-7:ℝ)+28 ≤ T := by
    rw [← Nat.cast_ofNat (n := 7), ← Nat.cast_sub (by omega : 7 ≤ n)]
    exact_mod_cast ht
  obtain ⟨h₁,h₂,h₃⟩ := intercepts (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
  refine le_trans ?_ ht'
  rcases le_max_iff.mp hb with h|h
  · have hj := lastBlock_le hu hd h
    push_cast at hj
    exact (mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (Nat.cast_nonneg n)).trans hj
  rcases le_max_iff.mp h with h|h
  · have hj := lastBlock_le hu hd h
    push_cast at hj
    exact (mul_le_mul_of_nonneg_left (add_le_add_left h₂ _) (Nat.cast_nonneg n)).trans hj
  have hj := lastBlock_le hu hd h
  push_cast at hj
  exact (mul_le_mul_of_nonneg_left (add_le_add_left h₃ _) (Nat.cast_nonneg n)).trans hj

private theorem early (hn : 7 < n) (hu : n ≤ 32) (hd : d ≤ 6)
    (ht : capacity 7 n d ≤ T) (ht' : 4*n ≤ T) :
    (n:ℝ)*(Real.log (Real.sqrt n*2/(8*1)) + d*0.694) ≤ T := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < Real.sqrt n*2/(8*1) := by positivity
  have h₄ : 4*(n:ℝ) ≤ T := by exact_mod_cast ht'
  have h₆ : (d:ℝ) ≤ 6 := by exact_mod_cast hd
  by_cases ha : n ≤ 10
  · have ha' : (n:ℝ) ≤ 10 := by exact_mod_cast ha
    have hs : Real.sqrt n ≤ 3.2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn'.le) ((mul_comm _ _).le.trans h₄)
    linarith only [h₆,hs,Real.log_le_sub_one_of_pos hx]
  have hlog : Real.log (Real.sqrt n*2/(8*1)) ≤ 0.41 := by
    have hn'' : (n:ℝ) ≤ 32 := by exact_mod_cast hu
    have hs : Real.sqrt n ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    rw [Real.log_le_iff_le_exp hx]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.41) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [hs]
  rcases hd.eq_or_lt with rfl|h
  · have hb := capacity_early hn (show 6 ≤ 7+1 by omega)
    have ht'' : 6*(n:ℝ) ≤ T + 15 := by
      exact_mod_cast (show 6*n ≤ T+15 by omega)
    have hn'' : (11:ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
    push_cast
    linarith only [hn'',ht'',mul_le_mul_of_nonneg_left hlog hn'.le]
  have hh : (d:ℝ) ≤ 5 := by exact_mod_cast (show d ≤ 5 by omega)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hn'.le) ((mul_comm _ _).le.trans h₄)
  linarith only [hh,hlog]

theorem Accurate.through_center_limit (a : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 7 < Fintype.card ι) (hu : Fintype.card ι ≤ 32)
    (he : 0 < ε) (h : Accurate a R M ε T) (ht : T < centerLimit (Fintype.card ι)) :
    (Fintype.card ι:ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  have hn' : (0:ℝ) < Fintype.card ι := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  by_cases h₄ : 4 * Fintype.card ι ≤ T
  · obtain ⟨d,hl,hh⟩ := capacity_count hn T
    by_cases hd : 7 ≤ d
    · have hp := Accurate.center_price_refined a hr hm hn he (by omega : 6 ≤ d) hh h
      have hv := log_price (c := 0.97 * 1.41606) (a := 1) (g := 1) hm hr he zero_lt_one zero_lt_one (by norm_num)
        (by norm_num) (Real.sqrt_pos.mpr hn') (le_of_eq (mul_one _).symm)
        (by simpa only [mul_one] using hp) le_rfl rate_center (d := d)
      exact (mul_le_mul_of_nonneg_left hv hn'.le).trans (late hn hu hd hl ht)
    have hp := Accurate.short_price a hr hm hn (by omega : d ≤ 7) hh h
    have hp' := hp.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
      (by positivity : 0 ≤ ε * Real.sqrt (Fintype.card ι)))
    have hv := log_price (c := 2) (a := 1) (g := 1) hm hr he zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (Real.sqrt_pos.mpr hn') (le_of_eq (mul_one _).symm)
      (by simpa only [mul_one] using hp') le_rfl log_two (d := d)
    exact (mul_le_mul_of_nonneg_left hv hn'.le).trans (early hn hu (by omega) hl h₄)
  have hx := Accurate.quadratic a hr hm he h
  rcases le_total (Real.log (M*R/(8*ε))) (max 4 (0.42*(Fintype.card ι:ℝ))) with hv|hv
  · rwa [min_eq_right hv] at hx
  rw [min_eq_left hv] at hx
  have h₄' : (T:ℝ) < 4 * Fintype.card ι := by exact_mod_cast lt_of_not_ge h₄
  linarith only [hx,h₄',mul_le_mul_of_nonneg_left
    (le_max_left (4:ℝ) (0.42 * (Fintype.card ι:ℝ))) hn'.le]

end ValueAdversary.Orthogonal
