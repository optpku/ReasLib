/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Probability.Distributions.Exponential.MGF

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential-law rate function

For an exponential law of rate `θ > 0`, the Fenchel conjugate of the extended
log-moment-generating function is `θ * x - log (θ * x) - 1` for `x > 0` and
infinite for `x ≤ 0`. Its unique zero is the mean `1 / θ`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open scoped ProbabilityTheory

namespace ProbabilityTheory

/-- For positive rate and positive argument, each affine summand with tilt below the rate
is bounded above by the finite branch of the exponential-law Fenchel conjugate. -/
private theorem expMeasureAffineSummand_le_closedForm
    {θ x t : ℝ} (hθ : 0 < θ) (hx : 0 < x) (ht : t < θ) :
    (((t * x : ℝ) : EReal) - Λ(id; expMeasure θ) t) ≤
      ((θ * x - Real.log (θ * x) - 1 : ℝ) : EReal) := by
  -- Proof comment: rewrite the summand with `y = x * (θ - t)`; then the claim is exactly
  -- `log y ≤ y - 1` for the positive quantity `y`.
  rw [extendedLogMomentGeneratingFunction_id_expMeasure_of_lt hθ ht]
  have hsub_pos : 0 < θ - t := sub_pos.mpr ht
  have hy : 0 < x * (θ - t) := mul_pos hx hsub_pos
  have hlog_mul : Real.log (x * (θ - t)) = Real.log x + Real.log (θ - t) := by
    rw [Real.log_mul hx.ne' hsub_pos.ne']
  have hlog_theta_x : Real.log (θ * x) = Real.log θ + Real.log x := by
    rw [Real.log_mul hθ.ne' hx.ne']
  have hdecomp :
      t * x - Real.log (θ / (θ - t)) =
        θ * x - Real.log (θ * x) + (Real.log (x * (θ - t)) - x * (θ - t)) := by
    rw [Real.log_div hθ.ne' hsub_pos.ne', hlog_mul, hlog_theta_x]
    ring
  have haux : Real.log (x * (θ - t)) - x * (θ - t) ≤ -1 := by
    linarith [Real.log_le_sub_one_of_pos hy]
  have hreal :
      t * x - Real.log (θ / (θ - t)) ≤ θ * x - Real.log (θ * x) - 1 := by
    linarith [hdecomp, haux]
  rw [← EReal.coe_sub]
  exact EReal.coe_le_coe hreal

/-- The Fenchel conjugate of the extended log-moment-generating function of an exponential
law with positive rate is `⊤` at every nonpositive argument. -/
private theorem conjugate_extendedCgf_expMeasure_eq_top_of_nonpos
    {θ x : ℝ} (hθ : 0 < θ) (hx : x ≤ 0) :
    conjugate_function_primal (Λ(id; expMeasure θ)) x = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).2
  intro y
  rw [conjugate_function_primal_real_apply]
  by_cases hx0 : x = 0
  · let t0 : ℝ := θ - θ * Real.exp (y + 1)
    have ht0 : t0 < θ := by
      -- Proof comment: the witness tilt stays in the admissible region because `exp (y + 1) > 0`.
      dsimp [t0]
      exact sub_lt_self _ (mul_pos hθ (Real.exp_pos _))
    have hmem :
        ((((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0)) ∈
          Set.range (fun t : ℝ ↦ ((t * x : ℝ) : EReal) - Λ(id; expMeasure θ) t) :=
      ⟨t0, rfl⟩
    have hwitness :
        (y : EReal) < (((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0) := by
      subst hx0
      rw [extendedLogMomentGeneratingFunction_id_expMeasure_of_lt hθ ht0]
      have hratio :
          θ / (θ - t0) = Real.exp (-(y + 1)) := by
        have hden : θ - t0 = θ * Real.exp (y + 1) := by
          dsimp [t0]
          ring
        rw [hden, Real.exp_neg]
        field_simp [hθ.ne', (Real.exp_pos (y + 1)).ne']
      have hreal : -Real.log (θ / (θ - t0)) = y + 1 := by
        rw [hratio, Real.log_exp, neg_neg]
      rw [← EReal.coe_sub, mul_zero, zero_sub, hreal]
      exact EReal.coe_lt_coe (lt_add_of_pos_right y zero_lt_one)
    exact lt_of_lt_of_le hwitness (le_sSup hmem)
  · have hxneg : x < 0 := lt_of_le_of_ne hx hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (y / (-x))
    let t0 : ℝ := -(n : ℝ)
    have ht0 : t0 < θ := by
      -- Proof comment: every nonpositive tilt lies strictly below the positive rate parameter.
      dsimp [t0]
      exact (neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hθ
    have hmem :
        ((((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0)) ∈
          Set.range (fun t : ℝ ↦ ((t * x : ℝ) : EReal) - Λ(id; expMeasure θ) t) :=
      ⟨t0, rfl⟩
    have hwitness :
        (y : EReal) < (((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0) := by
      rw [extendedLogMomentGeneratingFunction_id_expMeasure_of_lt hθ ht0]
      have hxpos : 0 < -x := by linarith
      have hlinear : y < (n : ℝ) * (-x) := by
        have hn' : y / (-x) < (n : ℝ) := by
          exact_mod_cast hn
        exact (div_lt_iff₀ hxpos).mp hn'
      have hratio_nonneg : 0 ≤ θ / (θ + n) := by positivity
      have hratio_le_one : θ / (θ + n) ≤ 1 := by
        have hden_pos : 0 < θ + n := by positivity
        apply (div_le_iff₀ hden_pos).2
        rw [one_mul]
        exact le_add_of_nonneg_right (Nat.cast_nonneg n)
      have hlog_nonpos : Real.log (θ / (θ + n)) ≤ 0 :=
        Real.log_nonpos hratio_nonneg hratio_le_one
      have hsummand :
          y < (-(n : ℝ)) * x - Real.log (θ / (θ + n)) := by
        have hlinear' : y < (-(n : ℝ)) * x := by
          nlinarith
        linarith
      have hsummand' :
          y < t0 * x - Real.log (θ / (θ - t0)) := by
        simpa only [t0, sub_neg_eq_add] using hsummand
      rw [← EReal.coe_sub]
      exact_mod_cast hsummand'
    exact lt_of_lt_of_le hwitness (le_sSup hmem)

-- Proof sketch: split on `0 < x`; on the positive branch, substitute the explicit optimizer
-- `t = θ - 1 / x` into the Legendre transform of `Λ`, and on the nonpositive branch use that the
-- supremum diverges to `∞`.
/-- For the exponential law with positive rate `θ`, the Fenchel conjugate of its extended
log-moment-generating function is `θ * x - log (θ * x) - 1` at positive `x` and `⊤`
at nonpositive `x`. -/
theorem conjugate_extendedCgf_expMeasure_eq
    {θ x : ℝ} (hθ : 0 < θ) :
    conjugate_function_primal (Λ(id; expMeasure θ)) x =
      if 0 < x then ((θ * x - Real.log (θ * x) - 1 : ℝ) : EReal) else ⊤ := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    apply le_antisymm
    · rw [conjugate_function_primal_real_apply]
      refine sSup_le ?_
      rintro _ ⟨t, rfl⟩
      by_cases ht : t < θ
      · exact expMeasureAffineSummand_le_closedForm hθ hx ht
      · -- Proof comment: once the tilt crosses `θ`, the exponential moment diverges and the
        -- corresponding affine summand drops to `⊥`.
        change ((t * x : ℝ) : EReal) - Λ(id; expMeasure θ) t ≤
          ((θ * x - Real.log (θ * x) - 1 : ℝ) : EReal)
        rw [extendedLogMomentGeneratingFunction_id_expMeasure_of_ge hθ (le_of_not_gt ht),
          EReal.sub_top]
        exact bot_le
    · rw [conjugate_function_primal_real_apply]
      let t0 : ℝ := θ - 1 / x
      have ht0 : t0 < θ := by
        -- Proof comment: the optimizer `θ - 1 / x` lies inside the admissible strip because
        -- `1 / x > 0`.
        dsimp [t0]
        have hxinv : 0 < 1 / x := one_div_pos.mpr hx
        linarith
      have hmem :
          ((((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0)) ∈
            Set.range (fun t : ℝ ↦ ((t * x : ℝ) : EReal) - Λ(id; expMeasure θ) t) :=
        ⟨t0, rfl⟩
      have hEval :
          (((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0) =
            ((θ * x - Real.log (θ * x) - 1 : ℝ) : EReal) := by
        rw [extendedLogMomentGeneratingFunction_id_expMeasure_of_lt hθ ht0]
        have hreal :
            t0 * x - Real.log (θ / (θ - t0)) = θ * x - Real.log (θ * x) - 1 := by
          dsimp [t0]
          rw [show θ - (θ - 1 / x) = 1 / x by ring]
          have hdiv : θ / (1 / x) = θ * x := by
            field_simp [hx.ne']
          rw [hdiv]
          have hlin : (θ - 1 / x) * x = θ * x - 1 := by
            field_simp [hx.ne']
          linarith
        simpa using congrArg (fun z : ℝ ↦ (z : EReal)) hreal
      have hsSup :
          (((t0 * x : ℝ) : EReal) - Λ(id; expMeasure θ) t0) ≤
            sSup (Set.range fun t : ℝ ↦ ((t * x : ℝ) : EReal) - Λ(id; expMeasure θ) t) :=
        le_sSup hmem
      rw [hEval] at hsSup
      exact hsSup
  · rw [ite_eq_right hx]
    exact conjugate_extendedCgf_expMeasure_eq_top_of_nonpos hθ (le_of_not_gt hx)

-- Proof sketch: on `(0, ∞)`, differentiate `x ↦ θ x - log (θ x) - 1` and solve
-- `θ - 1 / x = 0`, obtaining `x = 1 / θ`; strict convexity then shows this is the unique zero.
/-- For the exponential law with positive rate `θ`, the Fenchel conjugate of the extended
log-moment-generating function has its unique zero at the mean `1 / θ`. -/
theorem conjugate_extendedCgf_expMeasure_eq_zero_iff {θ x : ℝ} (hθ : 0 < θ) :
    conjugate_function_primal (Λ(id; expMeasure θ)) x = 0 ↔ x = 1 / θ := by
  rw [conjugate_extendedCgf_expMeasure_eq hθ]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    constructor
    · intro hRate
      have hθx_pos : 0 < θ * x := mul_pos hθ hx
      by_cases hmul : θ * x = 1
      · exact (eq_div_iff hθ.ne').2 (by rw [mul_comm x θ, hmul])
      · -- Proof comment: off the minimizer `θ x = 1`, the strict logarithmic inequality forces
        -- the explicit rate to be strictly positive, contradicting `Λ*(x) = 0`.
        have hstrict : Real.log (θ * x) < θ * x - 1 :=
          Real.log_lt_sub_one_of_pos hθx_pos hmul
        have hpos : 0 < θ * x - Real.log (θ * x) - 1 := by
          linarith
        have hposE : (0 : EReal) < ((θ * x - Real.log (θ * x) - 1 : ℝ) : EReal) := by
          exact_mod_cast hpos
        rw [hRate] at hposE
        exact (lt_irrefl (0 : EReal) hposE).elim
    · intro hx_mean
      rw [hx_mean]
      have hmul : θ * (1 / θ) = 1 := by
        field_simp [hθ.ne']
      rw [hmul]
      norm_num
  · rw [ite_eq_right hx]
    constructor
    · intro hTop
      exfalso
      have htop : (⊤ : EReal) ≠ 0 := by simp
      exact htop hTop
    · intro hx_mean
      have hx_mean_pos : 0 < x := by
        rw [hx_mean]
        exact one_div_pos.mpr hθ
      exact (hx hx_mean_pos).elim

end ProbabilityTheory
