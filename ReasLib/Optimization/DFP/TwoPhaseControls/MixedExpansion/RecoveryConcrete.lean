/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.RecoveryDerivative
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.RecoveryDerivative

/-!
# Derivatives of the independent-radius recovery factors

The concrete recovery triple agrees pointwise with the analytic quotient
formula applied to the second-leg spectral and gradient pairs. Their base
values at zero radius and their first derivatives determine the derivative
of the whole triple, including the shape term with its squared gradient
factor. Substitution of the specified component jets gives explicit
coefficients in the mixed parameters.
-/

public section

noncomputable section

namespace DFP.TwoLeg.Mixed

/-- The concrete independent-radius recovery triple is
    represented pointwise by the analytic quotient adapter. -/
theorem independentRadiusRecoveryFactors_eq_analyticRecovery (θ : ℝ × ℝ × ℝ) :
    (fun r : ℝ ↦ independentRadiusRecoveryFactors (θ, r)) =
      AnalyticRecovery.recoveryFactors
        (fun r : ℝ ↦ independentRadiusSecondSpectral (θ, r))
        (fun r : ℝ ↦ independentRadiusSecondGradient (θ, r)) := by
  funext r
  unfold independentRadiusRecoveryFactors AnalyticRecovery.recoveryFactors
  rfl

/-- Corrected component jets at the canonical base give
    the recovered first-radius derivative, with the squared shape denominator accounted
    for explicitly. -/
theorem independentRadiusRecoveryFactors_hasDerivAt_corrected
    (θ : ℝ × ℝ × ℝ) (s₁ s₂ g₁ g₂ : ℝ)
    (hS : HasDerivAt
      (fun r : ℝ ↦ independentRadiusSecondSpectral (θ, r)) (s₁, s₂) 0)
    (hG : HasDerivAt
      (fun r : ℝ ↦ independentRadiusSecondGradient (θ, r)) (g₁, g₂) 0) :
    HasDerivAt (fun r : ℝ ↦ independentRadiusRecoveryFactors (θ, r))
      ((s₁ + 2 * g₁ - 2 * s₂ - g₂) / 2,
        (2 * s₂ + 2 * g₂ - s₁ - 4 * g₁, s₂)) 0 := by
  have hS0 : (fun r : ℝ ↦ independentRadiusSecondSpectral (θ, r)) 0 =
      (2, 1) := independentRadiusSecondSpectral_zero θ
  have hG0 : (fun r : ℝ ↦ independentRadiusSecondGradient (θ, r)) 0 =
      (1, 2) := independentRadiusSecondGradient_zero θ
  have hS₁ : HasDerivAt (fun r : ℝ ↦ (independentRadiusSecondSpectral (θ, r)).1) s₁ 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      using hS.hasFDerivAt.fst.hasDerivAt
  have hS₂ : HasDerivAt (fun r : ℝ ↦ (independentRadiusSecondSpectral (θ, r)).2) s₂ 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      using hS.hasFDerivAt.snd.hasDerivAt
  have hG₁ : HasDerivAt (fun r : ℝ ↦ (independentRadiusSecondGradient (θ, r)).1) g₁ 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      using hG.hasFDerivAt.fst.hasDerivAt
  have hG₂ : HasDerivAt (fun r : ℝ ↦ (independentRadiusSecondGradient (θ, r)).2) g₂ 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      using hG.hasFDerivAt.snd.hasDerivAt
  have hrec := recoveryFactors_hasDerivAt_of_componentJets
    (fun r : ℝ ↦ independentRadiusSecondSpectral (θ, r))
    (fun r : ℝ ↦ independentRadiusSecondGradient (θ, r))
    s₁ s₂ g₁ g₂ hS₁ hS₂ hG₁ hG₂ hS0 hG0
  rw [independentRadiusRecoveryFactors_eq_analyticRecovery θ]
  exact hrec

/-- Corrected second spectral and gradient jets at zero radius determine the derivative
of the independent-radius recovery factors. For `θ = (b, P, J)`, the radius coefficient is
`b * (6 * J + 5 * P - 276) / 18`, the shape coefficient is `b * (6 * J - P + 300) / 9`,
and the high-scale coefficient is `8 * b`. -/
theorem independentRadiusRecoveryFactors_hasDerivAt_of_correctedJets
    (θ : ℝ × ℝ × ℝ)
    (hS : HasDerivAt
      (fun r : ℝ ↦ independentRadiusSecondSpectral (θ, r))
      (θ.1 * (2 * θ.2.2 + θ.2.1 - 12), 8 * θ.1) 0)
    (hG : HasDerivAt
      (fun r : ℝ ↦ independentRadiusSecondGradient (θ, r))
      (0, 4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 6) / 9) 0) :
    HasDerivAt (fun r ↦ independentRadiusRecoveryFactors (θ, r))
      (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 276) / 18,
        (θ.1 * (6 * θ.2.2 - θ.2.1 + 300) / 9, 8 * θ.1)) 0 := by
  have h := independentRadiusRecoveryFactors_hasDerivAt_corrected θ
    (θ.1 * (2 * θ.2.2 + θ.2.1 - 12)) (8 * θ.1) 0
    (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 6) / 9) hS hG
  refine h.congr_deriv ?_
  apply Prod.ext
  · dsimp only
    ring
  · apply Prod.ext
    · dsimp only
      ring
    · rfl

end DFP.TwoLeg.Mixed
