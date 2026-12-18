/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weights for an accelerated step with constant Hessian
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

/-- Portion of the remainder charged to the preceding step. -/
def share (j : ℕ) := (j:ℝ) / (5*(j+2))

def delta (j : ℕ) := ((j:ℝ)+1)*(j+2)/2

def scale (j : ℕ) := Real.sqrt (delta j / 3)

def ratio (j : ℕ) := ((j:ℝ)+3)/3

def speed (j : ℕ) := ratio j / scale j

variable (j : ℕ)

theorem share_bounds : 0 ≤ share j ∧ share j ≤ 1/5 := by
  unfold share
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem share_mono : share j ≤ share (j+1) := by
  simp only [share,Nat.cast_add,Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem share_step : share (j+1) * delta (j+1) = 1/5 * delta j := by
  simp only [share,delta,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem delta_pos : 0 < delta j := by unfold delta; positivity

theorem ratio_pos : 0 < ratio j := by unfold ratio; positivity

theorem scale_pos : 0 < scale j :=
  Real.sqrt_pos.mpr (div_pos (delta_pos j) (by norm_num))

theorem scale_sq : scale j ^ 2 = delta j / 3 :=
  Real.sq_sqrt (div_nonneg (delta_pos j).le (by norm_num))

theorem rate : speed j * scale j = ratio j := div_mul_cancel₀ _ (scale_pos j).ne'

theorem speed_sq : speed j ^ 2 * (((j:ℝ)+1)*(j+2)) = 2/3 * ((j:ℝ)+3)^2 := by
  have h := congrArg (· ^ 2) (rate j)
  rw [mul_pow,scale_sq,ratio,delta] at h
  linarith only [h]

theorem speed_bounds (hj : 1 ≤ j) :
    0.816 ≤ speed j ∧ speed j ≤ 4/3 ∧
    1 - share j ≤ 0.8 + 0.4*(speed j-0.816) := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h := speed_sq j
  have h₁ : 0.816*((j:ℝ)+2)+1 ≤ speed j * ((j:ℝ)+2) := by
    have hp : 0 < speed j := div_pos (ratio_pos j) (scale_pos j)
    apply le_of_sq_le_sq _ (mul_nonneg hp.le (by positivity))
    apply (mul_le_mul_iff_right₀ (show 0 < (j:ℝ)+1 by positivity)).mp
    linarith only [congrArg (· * ((j:ℝ)+2)) h,hj',sq_nonneg (j:ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) j) 3]
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (show 0 < (j:ℝ)+2 by positivity)).mp
    linarith only [h₁]
  · apply le_of_sq_le_sq _ (by norm_num)
    apply (mul_le_mul_iff_left₀ (show 0 < ((j:ℝ)+1)*(j+2) by positivity)).mp
    linarith only [h,hj',one_le_pow₀ hj' (n := 2)]
  · unfold share
    field_simp
    linarith only [h₁]

end AcceleratedCubic.Consecutive
