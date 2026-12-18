/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An unbounded sequence of blocks with twenty directions of memory

The displacements shrink by 18/25 and the slope budgets by 61/100
in chronological order. In the normal direction the measurement
starts at (61/72)^20 of full strength and recovers by 72/61 per block.
Only the last three levels need distinct radius estimates.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

namespace Recovery

def rule (d : ℕ) : Rule 20 d where
  θ i := (61/72 : ℝ)^(20-i)
  η := 72/61
  one_le := by norm_num
  lo i := by positivity
  hi i := pow_le_one₀ (by norm_num) (by norm_num)
  relax i := by
    by_cases hi : i < 20
    · rw [show 20-i = 20-(i+1)+1 by omega, pow_succ]
      exact le_of_eq (by ring)
    simp only [Nat.sub_eq_zero_of_le (by omega : 20 ≤ i+1),
      Nat.sub_eq_zero_of_le (by omega : 20 ≤ i), pow_zero]
    norm_num
  forget := Or.inr fun i hi => by rw [Nat.sub_eq_zero_of_le hi, pow_zero]

def scale (k : ℕ) : ℝ := (25/18 : ℝ)^k
def slope (k : ℕ) : ℝ := (100/61 : ℝ)^k

def factor : ℕ → ℝ
  | 0 => 1
  | 1 => 1.234
  | 2 => 1.34
  | _+3 => 1.444

def radius (k : ℕ) := factor k * scale k
def err (k i : ℕ) := (1.444:ℝ) * scale k * (18/25 : ℝ)^(20-i)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity
theorem slope_pos (k : ℕ) : 0 < slope k := by unfold slope; positivity

theorem scale_step (k : ℕ) : scale k = 0.72 * scale (k+1) := by
  unfold scale
  rw [pow_succ]
  ring

theorem slope_step (k : ℕ) : slope k = 0.61 * slope (k+1) := by
  unfold slope
  rw [pow_succ]
  ring

theorem factor_bounds (k : ℕ) :
    0 ≤ factor k ∧ factor k ≤ 1.444 ∧
      (0.72 * factor k)^2 + 2*0.0015 + 1 ≤ factor (k+1)^2 := by
  match k with
  | 0 | 1 | 2 | _+3 => norm_num [factor]

theorem error_bound (k : ℕ) : err k 0 ≤ 0.0015 * scale (k+1) := by
  unfold err
  rw [scale_step k, mul_comm _ (0.72 * _), mul_assoc]
  linarith only [scale_pos (k+1)]

theorem reach (k : ℕ) : radius k ^ 2 + 2 * scale (k+1) * err k 0 + scale (k+1)^2 ≤
    radius (k+1)^2 := by
  have he := mul_le_mul_of_nonneg_left (error_bound k) (scale_pos (k+1)).le
  have hf := mul_le_mul_of_nonneg_right (factor_bounds k).2.2 (sq_nonneg (scale (k+1)))
  unfold radius
  rw [scale_step k]
  linarith only [he,hf]

theorem weight (k : ℕ) : slope k * scale k = (1250/549 : ℝ)^k := by
  unfold scale slope
  rw [← mul_pow]
  norm_num

theorem margin_coef (k : ℕ) :
    0.48 * (0.4392 : ℝ)^(k+1) ≤
      0.6935 * (1 - 0.0015) - 0.04 - 0.4392 * factor k := by
  match k with
  | 0 | 1 | 2 => norm_num [factor]
  | j+3 =>
    have he : (0.4392:ℝ)^(j+3+1) ≤ (0.4392:ℝ)^4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    unfold factor
    linarith

theorem margin (k : ℕ) :
    0.04 * slope (k+1) * scale (k+1) + slope k * radius k +
      0.6935 * slope (k+1) * (err k 0 - scale (k+1)) ≤ -0.48 := by
  have hp := slope_pos (k+1)
  have hs := scale_pos (k+1)
  have he := mul_le_mul_of_nonneg_left (error_bound k) hp.le
  have hm := mul_le_mul_of_nonneg_right (margin_coef k) (mul_pos hp hs).le
  rw [mul_assoc (0.48:ℝ), show (0.4392:ℝ)^(k+1) * (slope (k+1) * scale (k+1)) = 1 by
    rw [weight, ← mul_pow]; norm_num] at hm
  unfold radius
  rw [scale_step k, slope_step k]
  linarith only [he, hm]

def plan (d : ℕ) : Plan 20 d where
  r := rule d
  p := slope
  h k := 0.04 * slope k * scale k
  loss := 0
  certified := Rule.basic _
  b k _ := 0.6935 * slope (k+1)
  step k := scale (k+1)
  radius := radius
  spread k := (25/7) * scale k
  err := err
  gain := 0.48
  gain_pos := by norm_num
  gain_le := by norm_num
  p0 := pow_zero _
  p_pos := slope_pos
  h_pos k := by have := slope_pos k; have := scale_pos k; positivity
  lower k _ _ _ _ := by
    simp only [rule, Nat.sub_zero, slope_step k]
    linarith only [slope_pos (k+1)]
  step_pos k := (scale_pos _).le
  radius0 := by norm_num [radius, factor, scale]
  radius_pos k := mul_nonneg (factor_bounds k).1 (scale_pos k).le
  spread0 := by norm_num [scale]
  spread_pos k := mul_pos (by norm_num) (scale_pos _)
  err_pos k i := by unfold err; have := scale_pos k; positivity
  budget k _ _ _ _ := by
    simp only [rule, slope_step k]
    linarith only [sq_nonneg (slope (k+1))]
  height k _ := by
    have hp := mul_pos (slope_pos (k+1)) (scale_pos (k+1))
    simp only [rule, Nat.sub_zero, slope_step k, scale_step k]
    linarith only [hp]
  reach k _ := reach k
  width k _ := by rw [scale_step k]; exact le_of_eq (by ring)
  earlier k _ i hi := by
    unfold err
    rw [show 20-i = 20-(i+1)+1 by omega, pow_succ, scale_step k]
    exact le_of_eq (by ring)
  expire k _ := by
    simp only [err, Nat.sub_self, pow_zero, mul_one, radius]
    exact mul_le_mul_of_nonneg_right (factor_bounds k).2.1 (scale_pos k).le
  margin k _ _ _ ht := by
    refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left ?_ ht) (slope_pos k).le)) le_rfl) (margin k)
    exact mul_nonneg (factor_bounds k).1 (scale_pos k).le

end Recovery

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {q d B T : ℕ}

/-- Uniform over arbitrarily many completed blocks. The first twenty
directions of memory cost twenty coordinates, independently of d. -/
theorem Accurate.recovery (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hq : 0 < q) (hc : 20 + B + q ≤ Fintype.card ι) (hlo : d * B ≤ T)
    (hhi : T < (d+1)*B) (h : Accurate p R M ε T) :
    M*R * Real.sqrt q * 0.48 ≤ ε * Real.sqrt (Fintype.card ι) *
      (25/7 * (1250/549 : ℝ)^d) := by
  have he := (Recovery.plan d).price p hr hm hq hc hlo hhi h
  simpa only [Recovery.plan, mul_left_comm (Recovery.slope d) (25/7) (Recovery.scale d),
    Recovery.weight] using he

end ValueAdversary.Orthogonal
