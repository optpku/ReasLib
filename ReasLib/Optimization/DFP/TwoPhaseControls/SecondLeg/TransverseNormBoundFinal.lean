/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleStationarity
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleJetCertificate
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleStationarityNeighborhood
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleStationarity
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleJetCertificate
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleStationarityNeighborhood

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-!
# Unconditional cubic transverse-derivative bound

This module packages scalar second-scale stationarity into a bundled second-jet
vanishing statement and applies that statement to obtain a uniform cubic bound
for the transverse derivative of the low gradient factor.
-/

/-- The unconditional scalar second-scale stationarity law, packaged as a
second-scale certificate for the transverse derivative family. -/
theorem lowGradientTransverseSecondScaleCertificate_final :
    LowGradientTransverseSecondScaleCertificate where
  scalar_second := lowGradientTransverseFDerivFamily_scalar_secondScale_eventually

/-- Near the positive transverse base point, the bundled second iterated
second-scale jet of the transverse derivative family eventually vanishes. -/
theorem lowGradientTransverseFDerivFamily_secondScaleJet_eventually_zero_final :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0 :=
  lowGradientTransverseSecondScaleCertificate_final.eventually_secondScaleJet

/-- The transverse Fréchet derivative of the low gradient factor satisfies an
unconditional uniform cubic bound near the canceled base point. -/
theorem lowGradientFactorTransverseFDeriv_norm_bound :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖
        ≤ C * ‖x.1 ^ (3 : ℕ)‖ :=
  lowGradientFactorTransverseFDeriv_norm_bound_of_secondScaleJet
    lowGradientTransverseFDerivFamily_secondScaleJet_eventually_zero_final

end DFP.SecondLeg
