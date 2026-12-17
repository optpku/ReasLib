/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local contraction of cubic regularization

The scalar hypotheses express quadratic growth at the new point, the model
comparison with the solution, and the gradient residual estimate.
-/

public section

namespace AcceleratedCubic

/-- Inside the local radius the model bound contracts the error uniformly.
The gradient residual upgrades this contraction to a quadratic recurrence. -/
theorem local_step {σ L d e g : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hin : L * d ≤ σ)
    (hlower : σ / 2 * e ^ 2 ≤ g) (hupper : g ≤ L / 3 * d ^ 3)
    (hres : σ * e ≤ 2 * L * (e + d) ^ 2) :
    e ≤ (5 / 6 : ℝ) * d ∧ e ≤ (8 * L / σ) * d * d := by
  have hc : e ≤ (5 / 6 : ℝ) * d := by
    apply (pow_le_pow_iff_left₀ he (by positivity) (show 2 ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_left _ hσ
    linarith only [hlower, hupper, mul_le_mul_of_nonneg_right hin (sq_nonneg d),
      mul_nonneg hσ.le (sq_nonneg d)]
  refine ⟨hc, ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hσ]
  have hh := pow_le_pow_left₀ (add_nonneg he hd) (show e + d ≤ 2 * d by linarith) 2
  linarith only [hres, mul_le_mul_of_nonneg_left hh hL.le]

/-- A recurrence valid within the radius stays valid forever once entered. -/
theorem local_tail {e : ℕ → ℝ} {L σ : ℝ} (hL : 0 < L)
    (he : ∀ n, 0 ≤ e n) (h0 : L * e 0 ≤ σ)
    (hstep : ∀ n, L * e n ≤ σ →
      e (n + 1) ≤ (5 / 6 : ℝ) * e n ∧ e (n + 1) ≤ (8 * L / σ) * e n * e n) :
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ n, e (n + 1) ≤ (8 * L / σ) * e n * e n := by
  have hin (n : ℕ) : L * e n ≤ σ := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      exact (mul_le_mul_of_nonneg_left
        (show e (n + 1) ≤ e n by linarith [(hstep n ih).1, he n]) hL.le).trans ih
  refine ⟨?_, fun n => (hstep n (hin n)).2⟩
  have hh : Filter.Tendsto (fun n : ℕ => (5 / 6 : ℝ) ^ n * e 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 5 / 6 by norm_num) (by norm_num)).mul_const (e 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh he
  intro n
  change e n ≤ (5 / 6 : ℝ) ^ n * e 0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith only [ih, (hstep n (hin n)).1]

end AcceleratedCubic
