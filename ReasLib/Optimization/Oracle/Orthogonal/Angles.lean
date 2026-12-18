/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Scale
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A support budget that retains eleven axes

The weight of an axis can recover faster while the corresponding
component contributes little to the final value. All constants are
rational. The negative offset in the slope creates a uniform surplus
that pays for the gap at the terminal point.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

namespace Adaptive

def weight : ℕ → ℝ
  | 0 => 0.03805
  | 1 => 0.05777
  | 2 => 0.08762
  | 3 => 0.13255
  | 4 => 0.19935
  | 5 => 0.29591
  | 6 => 0.42752
  | 7 => 0.5876
  | 8 => 0.74919
  | 9 => 0.87733
  | 10 => 0.95766
  | _+11 => 1

theorem full (i : ℕ) (hi : 11 ≤ i) : weight i = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  rfl

theorem weight_bounds (i : ℕ) :
    0 < weight i ∧ weight i ≤ 1 ∧ weight (i+1) ≤ 1.52 * weight i ∧
      (weight (i+1) / weight i)^2 + 1.22 * (weight (i+1))^2 ≤ 1.52^2 := by
  by_cases hi : 11 ≤ i
  · rw [full _ hi, full _ (by omega)]
    norm_num
  interval_cases i <;> norm_num [weight]

def rule (d : ℕ) : Rule 11 d where
  θ := weight
  η := 1.52
  one_le := by norm_num
  lo i := (weight_bounds i).1.le
  hi i := (weight_bounds i).2.1
  relax i := (weight_bounds i).2.2.1
  forget := Or.inr full

theorem certified (d : ℕ) : (rule d).Certified 1.22 := by
  refine ⟨by norm_num, by norm_num [rule], fun i => ?_⟩
  exact ⟨_, mul_div_cancel₀ _ (weight_bounds i).1.ne', (weight_bounds i).2.2.2⟩

def slope (k : ℕ) := (9/4:ℝ) * (125/81:ℝ)^k - 5/4
def scale (k : ℕ) := (1000/711:ℝ)^k

theorem slope_one (k : ℕ) : 1 ≤ slope k := by
  unfold slope
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 125/81) (n := k)]

theorem slope_pos (k : ℕ) : 0 < slope k := zero_lt_one.trans_le (slope_one _)

theorem scale_one (k : ℕ) : 1 ≤ scale k :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1000/711)

theorem scale_pos (k : ℕ) : 0 < scale k := zero_lt_one.trans_le (scale_one _)

theorem slope_step (k : ℕ) : slope (k+1) = 125/81 * slope k + 55/81 := by
  unfold slope
  rw [pow_succ]
  ring

theorem scale_step (k : ℕ) : scale k = 0.711 * scale (k+1) := by
  unfold scale
  rw [pow_succ]
  ring

def height (k : ℕ) := 0.046 * (slope k - 55/81) * scale k

def angle (t : ℝ) := 0.0475 + 0.6878*t

def tilt (k : ℕ) (t : ℝ) := 125/81 * slope k * angle t + 55/81

theorem height_nonneg (k : ℕ) : 0 ≤ height k := by
  have h : 0 ≤ slope k - 55/81 := by linarith [slope_one k]
  unfold height
  have := scale_pos k
  positivity

theorem height_step (k : ℕ) :
    height k + slope k * (weight 0 * scale (k+1)) ≤ height (k+1) := by
  unfold height
  rw [weight, scale_step k, slope_step k]
  linarith only [scale_pos (k+1), mul_pos (slope_pos k) (scale_pos (k+1))]

theorem angle_low (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : slope k * weight 0 ≤ tilt k t := by
  unfold tilt angle
  rw [weight]
  linarith only [slope_pos k, mul_nonneg (slope_pos k).le ht]

theorem angle_cost (t : ℝ) :
    (0.648:ℝ)^2 * (1.52^2 - 1.22*t^2) + angle t ^ 2 ≤ 1 := by
  unfold angle
  linarith only [sq_nonneg (t - 3267050 / 3921404)]

theorem budget (k : ℕ) (t : ℝ) (ht : t ≤ 1) :
    slope k ^ 2 * (1.52^2 - 1.22*t^2) + tilt k t ^ 2 ≤ slope (k+1)^2 := by
  have hs := slope_pos k
  have ha : angle t ≤ 1 := by unfold angle; linarith
  have he := mul_le_mul_of_nonneg_left (angle_cost t) (sq_nonneg (125/81 * slope k))
  have hf := mul_le_of_le_one_right hs.le ha
  rw [tilt, slope_step k]
  linarith only [he,hf]

end Adaptive

end ValueAdversary.Orthogonal
