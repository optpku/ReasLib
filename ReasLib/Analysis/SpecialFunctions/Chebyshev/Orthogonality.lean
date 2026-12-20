/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.SpecialFunctions.TrigonometricIntegrals

/-!
# Orthogonality of Chebyshev polynomials of the second kind

The measure `Polynomial.Chebyshev.measureU` on `[-1, 1]` has
density `(2 / π) * √(1 - x²)` with respect to Lebesgue measure.
Under the substitution `x = cos θ`, integration against this measure
uses the weight `(2 / π) * sin² θ` on `[0, π]`. The trigonometric
formula for the second-kind Chebyshev polynomials then reduces their
orthonormality to the integral of a product of sines.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open Real intervalIntegral MeasureTheory

namespace Polynomial.Chebyshev

/-- The probability measure on `[-1, 1]` with density `(2 / π) * √(1 - x ^ 2)` with respect to
Lebesgue measure, expressed canonically as a reweighting of `measureT`. -/
@[expose] noncomputable def measureU : Measure ℝ :=
  measureT.withDensity (fun x ↦ ENNReal.ofReal ((2 / π) * (1 - x ^ 2)))

-- Proof sketch: expand `measureU` as a weighted Lebesgue measure and then apply the substitution
-- `x = cos θ` on `[-1, 1]`, using `dx = - sin θ dθ` and `√(1 - cos θ ^ 2) = sin θ` for
-- `θ ∈ [0, π]`.
/-- Integrating against `measureU` is the same as integrating along `x = cos θ` on `[0, π]` with
weight `(2 / π) * sin θ ^ 2`. -/
theorem integral_measureU_eq_integral_cos {f : ℝ → ℝ} :
    ∫ x, f x ∂ measureU = ∫ θ in 0..π, f (cos θ) * ((2 / π) * sin θ ^ 2) := by
  -- First rewrite the weighted measure integral back over `measureT`.
  rw [measureU,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x : ℝ ↦ ENNReal.ofReal ((2 / π) * (1 - x ^ 2)))
      (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f]
  simp_rw [smul_eq_mul]
  -- Then use the existing `x = cos θ` substitution for `measureT`.
  rw [integral_measureT_eq_integral_cos]
  refine integral_congr ?_
  intro θ hθ
  have htrig : 1 - cos θ ^ 2 = sin θ ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hnonneg : 0 ≤ (2 / π) * (1 - cos θ ^ 2) := by
    rw [htrig]
    positivity
  -- The density becomes `sin θ ^ 2` after the trigonometric normalization.
  change (ENNReal.ofReal ((2 / π) * (1 - cos θ ^ 2))).toReal * f (cos θ) =
    f (cos θ) * ((2 / π) * sin θ ^ 2)
  rw [ENNReal.toReal_ofReal hnonneg, htrig]
  ring

-- Proof sketch: rewrite the `measureU` integral using `integral_measureU_eq_integral_cos`, then
-- use `U_real_cos` to absorb each of the two sine factors from the measure into a polynomial
-- evaluation. This gives the normalized sine orthogonality integral on `[0, π]`.
/-- The Chebyshev polynomials of the second kind are orthonormal with respect to
the measure `measureU`, equivalently
`∫ x, (U_m x) * (U_n x) dν = 1` when `m = n` and `0` otherwise. -/
theorem integral_eval_U_real_mul_eval_U_real_measureU (m n : ℕ) :
    ∫ x, (U ℝ m).eval x * (U ℝ n).eval x ∂ measureU = if m = n then 1 else 0 := by
  -- Rewrite the `measureU` integral in `θ`-coordinates so the trigonometric evaluation formula
  -- for `U` can be applied directly.
  rw [integral_measureU_eq_integral_cos]
  calc
    ∫ θ in 0..π,
        (U ℝ m).eval (cos θ) * (U ℝ n).eval (cos θ) * ((2 / π) * sin θ ^ 2) =
        ∫ θ in 0..π,
          (2 / π) * sin ((((m : ℤ) + 1 : ℤ)) * θ) * sin ((((n : ℤ) + 1 : ℤ)) * θ) := by
            refine integral_congr ?_
            intro θ hθ
            have hUm := U_real_cos (θ := θ) (n := (m : ℤ))
            have hUn := U_real_cos (θ := θ) (n := (n : ℤ))
            -- The `sin θ ^ 2` weight absorbs the two `sin θ` factors from `U_real_cos`.
            calc
              (U ℝ m).eval (cos θ) * (U ℝ n).eval (cos θ) * ((2 / π) * sin θ ^ 2) =
                  (2 / π) *
                    (((U ℝ m).eval (cos θ) * sin θ) * ((U ℝ n).eval (cos θ) * sin θ)) := by
                      ring
              _ =
                  (2 / π) *
                    (sin ((((m : ℤ) + 1 : ℤ)) * θ) * sin ((((n : ℤ) + 1 : ℤ)) * θ)) := by
                      rw [hUm, hUn]
                      norm_num
              _ = (2 / π) * sin ((((m : ℤ) + 1 : ℤ)) * θ) * sin ((((n : ℤ) + 1 : ℤ)) * θ) := by
                      ring
    _ = if m = n then 1 else 0 := integral_sin_succ_mul_sin_succ m n

end Polynomial.Chebyshev
