/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/SecondLeg/TransverseNormBound.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleJetCertificate
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleStationarityFromChart
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleStationarityNeighborhood

public section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-!
# Uniform cubic bound for the transverse derivative of the low second-leg gradient factor

Flat scale charts near the transverse base point give scalar second-scale
stationarity at scale zero. The resulting vanishing of the bundled second
scale jet gives a uniform cubic estimate for the transverse derivative.
-/

/-- Eventual existence of flat scale charts near `(2, 1)` gives scalar
second-scale stationarity at scale zero in every transverse direction. -/
theorem LowGradientTransverseSecondScaleCertificate.of_flatScaleChart
    (hchart : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      HasLowGradientScaleFlatChart z.1 z.2) :
    LowGradientTransverseSecondScaleCertificate :=
  LowGradientTransverseSecondScaleCertificate.of_scalar_second
    (lowGradientTransverseFDerivFamily_eventually_of_flatScaleChart hchart)

/-- If flat scale charts exist eventually near `(2, 1)`, the bundled second
scale jet of the low gradient transverse derivative family vanishes eventually
at scale zero. -/
theorem transverseSecondScaleJet_zero_of_flatScaleChart
    (hchart : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      HasLowGradientScaleFlatChart z.1 z.2) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0 :=
  (LowGradientTransverseSecondScaleCertificate.of_flatScaleChart hchart).eventually_secondScaleJet

/-- If flat scale charts exist eventually near `(2, 1)`, then near
`(0, 2, 1)` the norm of the transverse Fréchet derivative of the low gradient
factor is bounded by a uniform positive constant times the absolute cube of
the signed scale. -/
theorem lowGradientTransverse_cubicBound_of_flatScaleChart
    (hchart : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      HasLowGradientScaleFlatChart z.1 z.2) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖
        ≤ C * ‖x.1 ^ (3 : ℕ)‖ :=
  lowGradientFactorTransverseFDeriv_norm_bound_of_secondScaleJet
    (transverseSecondScaleJet_zero_of_flatScaleChart hchart)

end DFP.SecondLeg
