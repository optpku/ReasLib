/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/AmplitudeSecondJet/RecoveredRadius.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeQuadraticTransport
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondQuadraticGerm

/-!
# Physical amplitude from the recovered radius factor

A physical amplitude continuous at zero inherits the quadratic germ of
the recovered radius factor if the two agree near zero. The factor is the
ratio of the low spectral and gradient product to the high product. Its
explicit mixed-parameter coefficients give a cubic remainder after
subtracting the quadratic amplitude model.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- A physical amplitude continuous at zero and equal near zero to the recovered
independent-radius factor has the displayed quadratic germ. -/
theorem recoveredAmplitudeQuadraticGerm
    (θ : ℝ × ℝ × ℝ) {amplitude : ℝ → ℝ}
    (hphysical : amplitude =ᶠ[𝓝 0]
      (fun r ↦
        (independentRadiusSecondSpectral (θ, r)).1 *
          (independentRadiusSecondGradient (θ, r)).1 /
          ((independentRadiusSecondSpectral (θ, r)).2 *
            (independentRadiusSecondGradient (θ, r)).2)))
    (hamplitude : ContinuousAt amplitude 0) :
    HasQuadraticGerm amplitude
      1 (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18)
      (-(36 * θ.2.2 ^ 2 * θ.1 ^ 2 - 21 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
          3636 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.1 ^ 2 * θ.1 ^ 2 +
          1158 * θ.2.1 * θ.1 ^ 2 - 450 * θ.1 ^ 2 - 486) / 162) := by
  have hfactor := independentRadiusRecoveryFactorQuadraticGerm θ
  exact hfactor.congr_of_eventuallyEq hphysical.symm hamplitude

/-- A physical amplitude continuous at zero and equal near zero to the recovered
independent-radius factor has a cubic remainder after subtracting the displayed
quadratic model. -/
theorem recoveredAmplitudeCubicRemainder
    (θ : ℝ × ℝ × ℝ) {amplitude : ℝ → ℝ}
    (hphysical : amplitude =ᶠ[𝓝 0]
      (fun r ↦
        (independentRadiusSecondSpectral (θ, r)).1 *
          (independentRadiusSecondGradient (θ, r)).1 /
          ((independentRadiusSecondSpectral (θ, r)).2 *
            (independentRadiusSecondGradient (θ, r)).2)))
    (hamplitude : ContinuousAt amplitude 0) :
    EqModPow 3
      (fun r ↦ amplitude r -
        quadraticModel 1 (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18)
          (-(36 * θ.2.2 ^ 2 * θ.1 ^ 2 - 21 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
            3636 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.1 ^ 2 * θ.1 ^ 2 +
            1158 * θ.2.1 * θ.1 ^ 2 - 450 * θ.1 ^ 2 - 486) / 162) r)
      (fun _ ↦ 0) := by
  have hgerm := recoveredAmplitudeQuadraticGerm
    θ hphysical hamplitude
  exact hgerm.to_quadraticRemainder

end DFP.TwoLeg.Mixed
