/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ObservableGermTransport
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.UniformTransport
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm

/-!
# Radius expansions of the recovered amplitude and frame angle

The first recovery factor is jointly three times continuously differentiable in
the parameters and radius at zero radius. Where the amplitude ratio agrees locally
with that factor, its radius expansion has constant term one and the recovered
linear and quadratic coefficients.

Joint local agreement with an angle normal form likewise transfers the given
two-term expansion of that form to the frame-angle increment. The module packages
the two expansions on the same parameter set.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- The first independent-radius recovery factor is jointly `C³` in the parameter triple
and radius at every point `(θ, 0)`. -/
theorem recoveredAmplitude_contDiffAt_zero
    (θ : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 3
      (Function.uncurry
        (fun η r ↦ (independentRadiusRecoveryFactors (η, r)).1)) (θ, 0) := by
  have hrec := independentRadiusRecoveryFactors_analyticAt_of_secondFactors θ
  have hfirst := analyticAt_fst.comp hrec
  have hfun :
      Function.uncurry
          (fun η r ↦ (independentRadiusRecoveryFactors (η, r)).1) =
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusRecoveryFactors z).1) := by
    funext z
    rfl
  rw [hfun]
  exact hfirst.contDiffAt

/-- If the amplitude ratio agrees jointly with the first recovered factor near `(θ, 0)`
for each `θ ∈ K`, it has the three-term radius germ with constant coefficient one
and the recovered linear and quadratic coefficients. At the same points, joint agreement
of the frame-angle increment with an angle normal form transports its supplied two-term
radius germ. -/
theorem pairedObservableGerms_of_recoveredAmplitude
    {K : Set (ℝ × ℝ × ℝ)}
    {angleNormalForm : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {angleCoeff : Fin 2 → (ℝ × ℝ × ℝ) → ℝ}
    (hamplitude : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
        (Function.uncurry
          (fun η r ↦ (independentRadiusRecoveryFactors (η, r)).1)))
    (hangle : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).frameAngleIncrement) =ᶠ[𝓝 (θ, 0)]
        (Function.uncurry angleNormalForm))
    (hangleGerm : IndependentRadiusTruncatedGerm angleNormalForm K 2 angleCoeff) :
    IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) K 3
        (fun n θ ↦
          (![1, recoveredAmplitudeLinearCoeff θ,
            recoveredAmplitudeQuadraticCoeff θ] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement) K 2 angleCoeff := by
  have hamplitudeGerm := recoveredAmplitudeTruncatedGerm
    (amplitude := fun θ r ↦ (independentRadiusRecoveryFactors (θ, r)).1) (K := K)
    (fun θ _ ↦ recoveredAmplitude_contDiffAt_zero θ) (by
      intro θ _
      filter_upwards [] with r
      simp only [independentRadiusRecoveryFactors])
  exact pairedObservableGerms_of_uncurry_eventuallyEq
    hamplitude hangle hamplitudeGerm hangleGerm

end DFP.TwoLeg.Mixed
