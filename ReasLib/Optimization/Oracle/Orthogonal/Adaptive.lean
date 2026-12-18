/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Angles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound for histories of arbitrary length with eleven retained axes
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

namespace Adaptive

def radius (k : ℕ) := 1.4563 * scale k
def err (k i : ℕ) := radius k * (0.711:ℝ)^(11-i)

theorem radius_pos (k : ℕ) : 0 < radius k :=
  mul_pos (by norm_num) (scale_pos _)

theorem err_bound (k : ℕ) : err k 0 ≤ 0.02431 * scale (k+1) := by
  unfold err radius
  rw [scale_step k]
  norm_num
  linarith only [scale_pos (k+1)]

theorem reach (k : ℕ) :
    radius k ^ 2 + 2 * scale (k+1) * err k 0 + scale (k+1) ^ 2 ≤ radius (k+1)^2 := by
  have he := mul_le_mul_of_nonneg_left (err_bound k) (scale_pos (k+1)).le
  unfold radius
  rw [scale_step k]
  linarith only [he, sq_nonneg (scale (k+1))]

theorem margin (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    height (k+1) + slope k * (t * radius k) + tilt k t * (err k 0 - scale (k+1)) ≤ -0.92 := by
  have hp := slope_pos k
  have hs := scale_pos (k+1)
  have hb := (mul_nonneg hp.le (weight_bounds 0).1.le).trans (angle_low k ht)
  have he := mul_le_mul_of_nonneg_left (err_bound k) hb
  have hl := scale_one k
  rw [scale_step k] at hl
  unfold tilt angle at he
  unfold height tilt angle radius
  rw [scale_step k, slope_step k]
  linarith only [he, hl, mul_pos hp hs, mul_nonneg (mul_pos hp hs).le ht]

def plan (d : ℕ) : Plan 11 d where
  r := rule d
  p := slope
  h := height
  b := tilt
  loss := 1.22
  certified := certified d
  step k := scale (k+1)
  radius := radius
  spread k := 3.5 * scale k
  err := err
  gain := 0.92
  gain_pos := by norm_num
  gain_le := by norm_num
  p0 := by norm_num [slope]
  p_pos := slope_pos
  h_pos := height_nonneg
  lower k _ _ ht _ := angle_low k ht
  step_pos k := (scale_pos _).le
  radius0 := by norm_num [radius,scale]
  radius_pos k := (radius_pos _).le
  spread0 := by norm_num [scale]
  spread_pos k := mul_pos (by norm_num) (scale_pos k)
  err_pos k i := mul_nonneg (radius_pos _).le (by positivity)
  budget k _ t _ ht := budget k t ht
  height k _ := height_step k
  reach k _ := reach k
  width k _ := by rw [scale_step k]; linarith only [scale_pos (k+1)]
  earlier k _ i hi := by
    unfold err radius
    rw [show 11-i = 11-(i+1)+1 by omega, pow_succ, scale_step k]
    exact le_of_eq (by ring)
  expire k _ := by simp [err]
  margin k _ t ht _ := margin k t ht

theorem cost (d : ℕ) :
    slope d * radius d ≤ (9/4 * 1.4563) * (125000/57591 : ℝ)^d := by
  unfold slope radius scale
  rw [show (125000/57591:ℝ) = 125/81 * (1000/711) by norm_num, mul_pow]
  linarith only [show 0 < (1000/711:ℝ)^d by positivity]

end Adaptive

end ValueAdversary.Orthogonal
