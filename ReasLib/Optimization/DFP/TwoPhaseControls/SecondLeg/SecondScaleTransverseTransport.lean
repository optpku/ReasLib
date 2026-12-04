/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import ReasLib.Analysis.Calculus.ContDiff.ThirdMixedJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicJet
public import ReasLib.Analysis.Calculus.ContDiff.PartialFDerivStationarity
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicJet

/-!
# Second scale derivatives of the transverse low-gradient factor

Suppose the low second-leg gradient factor has zero second derivative in signed
scale at scale zero for all transverse parameters near `(2, 1)`. Differentiating
this vanishing identity in the transverse variables and commuting derivatives
shows that the transverse Fréchet derivative also has zero second scale derivative
at zero when evaluated in any transverse direction.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-- If the pure second scale jet of the low gradient factor vanishes at scale zero
for parameters near `(2, 1)`, then for parameters near the same point and every
transverse direction, the scalar scale derivative of the evaluated transverse
partial derivative has derivative zero at scale zero. -/
theorem secondScaleTransverseStationarity
    (hscale : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2
        (fun ε : ℝ ↦ lowGradientFactor (ε, z)) 0 = 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), ∀ w : ℝ × ℝ,
      HasDerivAt
        (fun ε : ℝ ↦ deriv
          (fun t : ℝ ↦
            (lowGradientTransverseFDerivFamily z t) w) ε)
        0 0 := by
  have hanalytic : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      AnalyticAt ℝ lowGradientFactor ((0 : ℝ), z) := by
    have hslice : ContinuousAt
        (fun z : ℝ × ℝ ↦ ((0 : ℝ), z))
        ((2, 1) : ℝ × ℝ) := by
      fun_prop
    exact hslice.eventually lowGradientFactor_analyticAt.eventually_analyticAt
  have hscaleLocal : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      ∀ᶠ y : ℝ × ℝ in 𝓝 z,
        iteratedFDeriv ℝ 2
          (fun ε : ℝ ↦ lowGradientFactor (ε, y)) 0 = 0 :=
    eventually_eventually_nhds.2 hscale
  filter_upwards [hscaleLocal, hanalytic] with z hz hregular
  simpa only [lowGradientTransverseFDerivFamily, lowGradientFactor] using
    DFP.Calculus.hasDerivAt_deriv_partialFDeriv_of_eventually_scaleSecondJet_zero
      lowGradientFactor z hregular hz

end DFP.SecondLeg
