/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization under Apache 2.0.
Source: lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/HeatKernelsIntegrableOnInvSqrt.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace ReasLib.MeasureTheory

open Filter Set _root_.MeasureTheory

theorem integrableOn_inv_sqrt {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc (0 : ℝ) T) := by
  have hi : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow]

theorem integral_inv_sqrt {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Ioc (0 : ℝ) T, (Real.sqrt s)⁻¹) = 2 * Real.sqrt T := by
  calc
    (∫ s in Ioc (0 : ℝ) T, (Real.sqrt s)⁻¹) = ∫ s in Ioc (0 : ℝ) T, s ^ (-(1 / 2) : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      change (Real.sqrt s)⁻¹ = s ^ (-(1 / 2) : ℝ)
      rw [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow]
    _ = ∫ s in (0 : ℝ)..T, s ^ (-(1 / 2) : ℝ) :=
      (intervalIntegral.integral_of_le hT).symm
    _ = 2 * Real.sqrt T := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      norm_num [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring

end ReasLib.MeasureTheory
