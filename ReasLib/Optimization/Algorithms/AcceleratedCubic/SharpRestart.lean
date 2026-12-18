/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Restart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contraction at a certified accelerated cubic restart

The one-block gap inequality is an explicit hypothesis. The sharp product test
also applies when a rounded length is smaller than the usual cube-root threshold.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic

/-- The real lower bound on the block length implies the product test. -/
theorem block_product_of_threshold {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    {m : ℕ} (hm : (24 * Real.exp 1 / (σ / L)) ^ (1 / 3 : ℝ) ≤ m) :
    24 * Real.exp 1 * L ≤ σ * ((m : ℝ) * (m + 1) * (m + 2)) := by
  have h := pow_le_pow_left₀ (by positivity) hm 3
  rw [← Real.rpow_mul_natCast (by positivity)] at h
  norm_num at h
  rw [div_div_eq_mul_div, div_le_iff₀ hσ] at h
  have aux : (m : ℝ) ^ 3 ≤ (m : ℝ) * (m + 1) * (m + 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left aux hσ.le)

/-- Sharp one-block contraction of both the cubed distance and the objective gap.
The growth bound need only hold at the two endpoints. -/
theorem contract_exp {L σ a d d' g g' : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hd : 0 ≤ d)
    (ha : 24 * Real.exp 1 * L ≤ σ * a)
    (h₀ : σ / 3 * d ^ 3 ≤ g) (h₁ : σ / 3 * d' ^ 3 ≤ g')
    (hr : g' ≤ 8 * L / a * d ^ 3) :
    d' ^ 3 ≤ 1 / Real.exp 1 * d ^ 3 ∧ g' ≤ 1 / Real.exp 1 * g := by
  have hp : 0 < σ * a := lt_of_lt_of_le (by positivity) ha
  have hpa := pos_of_mul_pos_right hp hσ.le
  have hl : 8 * L / a ≤ 1 / Real.exp 1 * (σ / 3) := by
    field_simp
    linarith only [ha]
  have h := hr.trans (mul_le_mul_of_nonneg_right hl (pow_nonneg hd 3))
  rw [mul_assoc] at h
  refine ⟨?_, h.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))⟩
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left (h₁.trans h) (by positivity)

/-- Iterate a contraction factor of 1/e along a sequence of blocks. -/
theorem iterate_exp {g : ℕ → ℝ} (h : ∀ k, g (k + 1) ≤ 1 / Real.exp 1 * g k) (k : ℕ) :
    g k ≤ Real.exp (-(k : ℝ)) * g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (h k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    rw [← mul_assoc, one_div, ← Real.exp_neg, ← Real.exp_add, Nat.cast_succ]
    congr 2
    ring

end AcceleratedCubic
