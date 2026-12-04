/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradient-norm accuracy in a restart scheme

The restart estimate bounds the gradient norm at an auxiliary point by an
exponentially decaying term plus half of the target tolerance. With
`a = L3 * D ^ 2` and `x = a / ε`, the logarithmic threshold
`(3 / 2) * log (2 * √(x ^ 2 + x))` bounds the decaying term by `ε / 2`.
The gradient norm is therefore at most `ε` at every index meeting the threshold
when the auxiliary estimate holds.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 4.
-/

public section

open scoped Gradient

namespace ReasLib.Optimization.RestartingGradient

/-- For a real coefficient `a` and positive accuracy `ε`, the logarithmic threshold
`(3 / 2) log (2 √((a / ε)² + a / ε))` on the natural index `k` bounds
`exp (−2k / 3) * a * √(1 + ε / a)` by `ε / 2`. -/
theorem scalar_term_le_half_of_log_threshold
    {a ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk :
      (3 / 2 : ℝ) * Real.log (2 * Real.sqrt (((a / ε) ^ 2) + a / ε)) ≤
        (k : ℝ)) :
    Real.exp (-(2 * (k : ℝ) / 3)) * a * Real.sqrt (1 + ε / a) ≤ ε / 2 := by
  let x : ℝ := a / ε
  have hkx : (3 / 2 : ℝ) * Real.log (2 * Real.sqrt (x ^ 2 + x)) ≤ (k : ℝ) := by
    simpa [x] using hk
  by_cases hx : 0 < x
  · have ha_pos : 0 < a := by
      have hx' : 0 < a / ε := by simpa [x] using hx
      exact (div_pos_iff_of_pos_right hε).1 hx'
    have hquad_nonneg : 0 ≤ x ^ 2 + x := by
      nlinarith [hx]
    have hlog_arg_pos : 0 < 2 * Real.sqrt (x ^ 2 + x) := by
      have hquad_pos : 0 < x ^ 2 + x := by
        nlinarith [hx]
      have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + x) := Real.sqrt_pos.mpr hquad_pos
      nlinarith
    have hlog_le : Real.log (2 * Real.sqrt (x ^ 2 + x)) ≤ 2 * (k : ℝ) / 3 := by
      nlinarith [hkx]
    have harg_le : 2 * Real.sqrt (x ^ 2 + x) ≤ Real.exp (2 * (k : ℝ) / 3) := by
      exact (Real.log_le_iff_le_exp hlog_arg_pos).mp hlog_le
    have hsqrt_le_half :
        Real.exp (-(2 * (k : ℝ) / 3)) * Real.sqrt (x ^ 2 + x) ≤ 1 / 2 := by
      have hexp_pos : 0 < Real.exp (2 * (k : ℝ) / 3) := Real.exp_pos _
      have hsqrt_div : Real.sqrt (x ^ 2 + x) / Real.exp (2 * (k : ℝ) / 3) ≤ 1 / 2 := by
        refine (div_le_iff₀ hexp_pos).2 ?_
        linarith
      simpa [Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hsqrt_div
    have hsqrt_id : x * Real.sqrt (1 + 1 / x) = Real.sqrt (x ^ 2 + x) := by
      have hleft_nonneg : 0 ≤ x * Real.sqrt (1 + 1 / x) := by
        positivity
      have hright_nonneg : 0 ≤ Real.sqrt (x ^ 2 + x) := by
        positivity
      apply (mul_self_inj_of_nonneg hleft_nonneg hright_nonneg).1
      have hone_nonneg : 0 ≤ 1 + 1 / x := by
        positivity
      calc
        (x * Real.sqrt (1 + 1 / x)) * (x * Real.sqrt (1 + 1 / x)) =
            x ^ 2 * (Real.sqrt (1 + 1 / x)) ^ 2 := by
              ring
        _ = x ^ 2 * (1 + 1 / x) := by
          rw [Real.sq_sqrt hone_nonneg]
        _ = x ^ 2 + x := by
          field_simp [hx.ne']
        _ = Real.sqrt (x ^ 2 + x) * Real.sqrt (x ^ 2 + x) := by
          rw [← sq, Real.sq_sqrt hquad_nonneg]
    have ha_eq : a = ε * x := by
      dsimp [x]
      field_simp [hε.ne']
    have hdiv_eq : ε / (ε * x) = 1 / x := by
      field_simp [hε.ne', hx.ne']
    calc
      Real.exp (-(2 * (k : ℝ) / 3)) * a * Real.sqrt (1 + ε / a) =
          ε * (Real.exp (-(2 * (k : ℝ) / 3)) * (x * Real.sqrt (1 + 1 / x))) := by
            rw [ha_eq, hdiv_eq]
            ring
      _ = ε * (Real.exp (-(2 * (k : ℝ) / 3)) * Real.sqrt (x ^ 2 + x)) := by
        rw [hsqrt_id]
      _ ≤ ε * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le_half hε.le
      _ = ε / 2 := by ring
  · have hx_nonpos : x ≤ 0 := le_of_not_gt hx
    have ha_nonpos : a ≤ 0 := by
      have hx' : a / ε ≤ 0 := by simpa [x] using hx_nonpos
      simpa using (div_le_iff₀ hε).1 hx'
    have hfirst_nonpos :
        Real.exp (-(2 * (k : ℝ) / 3)) * a * Real.sqrt (1 + ε / a) ≤ 0 := by
      have hmid_nonpos : a * Real.sqrt (1 + ε / a) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha_nonpos (Real.sqrt_nonneg _)
      have hexp_nonneg : 0 ≤ Real.exp (-(2 * (k : ℝ) / 3)) := (Real.exp_pos _).le
      simpa [mul_assoc] using mul_nonpos_of_nonneg_of_nonpos hexp_nonneg hmid_nonpos
    linarith

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For positive accuracy `ε`, suppose the auxiliary points of a restarting scheme satisfy
`‖∇ f (yAux k)‖ ≤ exp (−2k / 3) * ↑L3 * D² * √(1 + ε / (↑L3 * D²)) + ε / 2`
at every natural index. Then `‖∇ f (yAux k)‖ ≤ ε` at each index `k` at or above
`(3 / 2) log (2 √(x² + x))`, where `x = ↑L3 * D² / ε`. -/
theorem gradient_norm_le_target_of_auxiliary_bound
    (f : E → ℝ) (L3 : NNReal) (D ε : ℝ) (yAux : ℕ → E)
    (hε : 0 < ε)
    (hbound :
      ∀ k : ℕ,
        ‖∇ f (yAux k)‖ ≤
          Real.exp (-(2 * (k : ℝ) / 3)) * (L3 : ℝ) * D ^ 2 *
              Real.sqrt (1 + ε / ((L3 : ℝ) * D ^ 2)) +
            ε / 2)
    (k : ℕ)
    (hk :
      (3 / 2 : ℝ) * Real.log
          (2 * Real.sqrt ((((L3 : ℝ) * D ^ 2 / ε) ^ 2) + (L3 : ℝ) * D ^ 2 / ε)) ≤
        (k : ℝ)) :
    ‖∇ f (yAux k)‖ ≤ ε := by
  have hfirst_le :
      Real.exp (-(2 * (k : ℝ) / 3)) * (L3 : ℝ) * D ^ 2 *
          Real.sqrt (1 + ε / ((L3 : ℝ) * D ^ 2)) ≤
        ε / 2 := by
    simpa [mul_assoc] using
      (scalar_term_le_half_of_log_threshold hε hk :
        Real.exp (-(2 * (k : ℝ) / 3)) * ((L3 : ℝ) * D ^ 2) *
            Real.sqrt (1 + ε / ((L3 : ℝ) * D ^ 2)) ≤
          ε / 2)
  linarith [hbound k, hfirst_le]

end ReasLib.Optimization.RestartingGradient
