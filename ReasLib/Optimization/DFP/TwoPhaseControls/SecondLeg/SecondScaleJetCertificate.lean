/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.SecondIteratedJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseScaleJetCertificate
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseScaleJetCertificate

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-!
# A second scale-jet certificate

This certificate isolates the second derivative in the signed scale variable needed by the
cubic transverse estimate. Scalar stationarity is transported to the canonical bundled
`iteratedFDeriv ℝ 2` statement by the general calculus adapters.
-/

/-! The concrete certificate contains only the source identity.  Joint analyticity already
supplies the regularity required by the generic adapter. -/

/-- Scalar second-scale stationarity holds eventually for every nearby transverse parameter
and every transverse direction. -/
structure LowGradientTransverseSecondScaleCertificate : Prop where
  scalar_second :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), ∀ w : ℝ × ℝ,
      HasDerivAt
        (fun ε : ℝ ↦ deriv
          (fun t : ℝ ↦ (lowGradientTransverseFDerivFamily z t) w) ε) 0 0

/-- Construct a certificate from eventual scalar second-scale stationarity. -/
def LowGradientTransverseSecondScaleCertificate.of_scalar_second
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), ∀ w : ℝ × ℝ,
      HasDerivAt
        (fun ε : ℝ ↦ deriv
          (fun t : ℝ ↦ (lowGradientTransverseFDerivFamily z t) w) ε) 0 0) :
    LowGradientTransverseSecondScaleCertificate :=
  ⟨h⟩

/-- The certificate yields eventual vanishing of the bundled second iterated scale jet. -/
theorem LowGradientTransverseSecondScaleCertificate.eventually_secondScaleJet
    (certificate : LowGradientTransverseSecondScaleCertificate) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0 := by
  filter_upwards [lowGradientTransverseFDerivFamily_eventually_contDiffAt_two,
    certificate.scalar_second] with z hregular hsecond
  exact iteratedFDeriv_two_eq_zero_of_scalar_second
    (lowGradientTransverseFDerivFamily z) hregular hsecond

end DFP.SecondLeg
