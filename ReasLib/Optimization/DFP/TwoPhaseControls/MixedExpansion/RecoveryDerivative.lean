/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Analytic.RecoveryFactors
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all ReasLib.Analysis.Calculus.Analytic.RecoveryFactors

public section

noncomputable section

namespace DFP.TwoLeg.Mixed

/-!
This companion isolates the one-dimensional quotient differentiation used by the independent
radius normal form.  The target coefficients are expressed as component derivatives, so the
downstream proof never has to unfold the recovery record or manipulate product derivatives.
-/

/- ReasLib/Optimization/DFP/TwoPhaseControls/MixedExpansion/RecoveryDerivative.lean:
Source module from DFP-ReasBook-4-32-1. -/
/-- Component derivative data at `(S 0, G 0) = ((2,1),(1,2))`
    determine the first derivative of the recovered radius, shape, and high-scale factors.  The
    squared denominator in the shape quotient contributes the coefficient `4 * g₁`. -/
theorem recoveryFactors_hasDerivAt_of_componentJets
    (S G : ℝ → ℝ × ℝ) (s₁ s₂ g₁ g₂ : ℝ)
    (hS₁ : HasDerivAt (fun t ↦ (S t).1) s₁ 0)
    (hS₂ : HasDerivAt (fun t ↦ (S t).2) s₂ 0)
    (hG₁ : HasDerivAt (fun t ↦ (G t).1) g₁ 0)
    (hG₂ : HasDerivAt (fun t ↦ (G t).2) g₂ 0)
    (hS0 : S 0 = (2, 1)) (hG0 : G 0 = (1, 2)) :
    HasDerivAt (fun t ↦ AnalyticRecovery.recoveryFactors S G t)
      ((s₁ + 2 * g₁ - 2 * s₂ - g₂) / 2,
        (2 * s₂ + 2 * g₂ - s₁ - 4 * g₁, s₂)) 0 := by
  have hdenRadius0 : (S 0).2 * (G 0).2 ≠ 0 := by
    rw [hS0, hG0]
    norm_num
  have hdenShape0 : (S 0).1 * (G 0).1 ^ 2 ≠ 0 := by
    rw [hS0, hG0]
    norm_num
  have hrec := AnalyticRecovery.hasDerivAt_recoveryFactors
    S G s₁ s₂ g₁ g₂ 0 hS₁ hS₂ hG₁ hG₂ hdenRadius0 hdenShape0
  apply hrec.congr_deriv
  ext <;> simp [hS0, hG0] <;> ring

end DFP.TwoLeg.Mixed
