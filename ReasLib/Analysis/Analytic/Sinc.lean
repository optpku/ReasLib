/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analyticity of the real sinc function

The real sinc function is analytic at zero by factoring the Taylor series of sine.
-/

public section

namespace Real

/-- The real sinc function is analytic at its removable singularity. -/
theorem analyticAt_sinc_zero :
    AnalyticAt ℝ Real.sinc 0 := by
  obtain ⟨F, hF_analytic, hsin_factor⟩ :=
    (Real.analyticAt_sin : AnalyticAt ℝ Real.sin 0).exists_eq_sum_add_pow_mul 1
  have hsin_factor' : ∀ x : ℝ, Real.sin x = x * F x := by
    intro x
    simpa [iteratedDeriv_zero] using hsin_factor x
  have hderiv_eq :
      deriv Real.sin 0 = deriv (fun x : ℝ ↦ x * F x) 0 :=
    congrArg (fun f : ℝ → ℝ ↦ deriv f 0) (funext hsin_factor')
  have hF_zero : F 0 = 1 := by
    rw [Real.deriv_sin,
      deriv_fun_mul (c := fun x : ℝ ↦ x) (d := F) (by fun_prop)
        hF_analytic.differentiableAt] at hderiv_eq
    simpa using hderiv_eq.symm
  have hF_eq_sinc : F = Real.sinc := by
    funext x
    by_cases hx : x = 0
    · subst x
      simpa [Real.sinc_zero] using hF_zero
    · rw [Real.sinc_of_ne_zero hx]
      apply (eq_div_iff hx).2
      simpa [mul_comm] using (hsin_factor' x).symm
  -- The Taylor factor is exactly the continuous extension `Real.sinc`.
  rwa [hF_eq_sinc] at hF_analytic

end Real
