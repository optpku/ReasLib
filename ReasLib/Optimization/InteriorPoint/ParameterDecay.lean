/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, Theorem 5.2.3.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A parameter decay estimate for path following

A step with positive weight w contracts the parameter by at least a fraction
γ / w and consumes at least κ w of the available objective gap. Combining
the two bounds over N steps yields an exponential estimate in N².
-/

public section

open Finset

namespace InteriorPoint

/-- Cauchy–Schwarz on a finite prefix of positive weights and their reciprocals. -/
theorem sq_le_sum_mul_sum_inv {w : ℕ → ℝ} {N : ℕ} (hw : ∀ i < N, 0 < w i) :
    (N : ℝ) ^ 2 ≤ (∑ i ∈ range N, w i) * ∑ i ∈ range N, (w i)⁻¹ := by
  have hprod : ∑ i ∈ range N, Real.sqrt (w i) * Real.sqrt ((w i)⁻¹) = (N : ℝ) := by
    calc
      _ = ∑ _i ∈ range N, (1 : ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        have h := hw i (mem_range.mp hi)
        rw [← Real.sqrt_mul h.le, mul_inv_cancel₀ h.ne', Real.sqrt_one]
      _ = _ := by simp
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt ((w i)⁻¹))
  rw [← hprod]
  refine h.trans_eq (congrArg₂ (· * ·) ?_ ?_)
  · exact sum_congr rfl fun i hi => Real.sq_sqrt (hw i (mem_range.mp hi)).le
  · exact sum_congr rfl fun i hi =>
      Real.sq_sqrt (inv_nonneg.mpr (hw i (mem_range.mp hi)).le)

/-- Exponential bound after N updates under a cumulative budget. -/
theorem parameter_le_exp_of_weighted_steps {t w : ℕ → ℝ} {γ κ gap : ℝ} {N : ℕ}
    (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hgap : 0 ≤ gap)
    (ht₀ : t 0 ≤ 1) (ht : ∀ i < N, 0 ≤ t i) (hw : ∀ i < N, 0 < w i)
    (hstep : ∀ i < N, t (i + 1) ≤ t i * (1 - γ / w i))
    (hbudget : κ * (∑ i ∈ range N, w i) ≤ gap) :
    t N ≤ Real.exp (-(γ * κ * (N : ℝ) ^ 2 / gap)) := by
  have hprefix : ∀ n ≤ N, t n ≤ Real.exp (-(γ * ∑ i ∈ range n, (w i)⁻¹)) := by
    intro n
    induction n with
    | zero => intro; simpa using ht₀
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      calc
        _ ≤ t n * (1 - γ / w n) := hstep n hn'
        _ ≤ t n * Real.exp (-(γ * (w n)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (ht n hn')
          rw [div_eq_mul_inv, sub_eq_neg_add]
          exact Real.add_one_le_exp _
        _ ≤ Real.exp (-(γ * ∑ i ∈ range n, (w i)⁻¹)) * Real.exp (-(γ * (w n)⁻¹)) :=
          mul_le_mul_of_nonneg_right (ih hn'.le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, sum_range_succ, mul_add, neg_add]
  refine (hprefix N le_rfl).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hs : 0 ≤ ∑ i ∈ range N, (w i)⁻¹ :=
    sum_nonneg fun i hi => inv_nonneg.mpr (hw i (mem_range.mp hi)).le
  rcases hgap.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact mul_nonneg hγ hs
  rw [div_le_iff₀ h]
  calc
    _ ≤ γ * κ * ((∑ i ∈ range N, w i) * ∑ i ∈ range N, (w i)⁻¹) :=
      mul_le_mul_of_nonneg_left (sq_le_sum_mul_sum_inv hw) (mul_nonneg hγ hκ)
    _ = γ * (∑ i ∈ range N, (w i)⁻¹) * (κ * ∑ i ∈ range N, w i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hγ hs)

end InteriorPoint
