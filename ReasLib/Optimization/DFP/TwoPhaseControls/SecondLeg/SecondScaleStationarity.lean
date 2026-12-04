/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleQuadraticGerm
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.PublicFactors
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.LowGradientIndependentRadiusBridge
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientGermTransport
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.Converse
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleTransverseTransport
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleComponentGerms
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.SecondScaleStationarityFromChart
import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientScaleSubstitution
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.PublicFactors
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.LowGradientIndependentRadiusBridge
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientGermTransport
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.Converse

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.SecondLeg

open DFP.TwoLeg.Mixed

/-! The scale-stationarity results are organized around a certificate for transporting
the factor data to an independent-radius representative. -/


/-- A factor-transport certificate records an eventual independent-radius representative,
its quadratic germ, and the regularity needed to extract the scale jet. -/
structure LowGradientIndependentRadiusScaleCertificate (p h : ℝ) : Prop where
  spectral_transport : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
    DFP.FirstLeg.spectralFactors ε p h =
      independentRadiusFirstSpectral ((ε, p, h), ε ^ 2)
  gradient_transport : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
    DFP.FirstLeg.gradientFactors ε p h =
      independentRadiusFirstGradient ((ε, p, h), ε ^ 2)
  independent_germ : HasQuadraticGerm
    (fun ε : ℝ ↦
      (independentRadiusSecondGradient ((ε, p, h), ε ^ 2)).1)
    1 0 0
  regularity : ContDiffAt ℝ 3
    (fun ε : ℝ ↦ lowGradientFactor (ε, p, h)) 0

/-- Construct a scale certificate from its spectral and gradient transports,
independent-radius germ, and regularity fields. -/
def LowGradientIndependentRadiusScaleCertificate.ofFields
    {p h : ℝ}
    (spectral_transport : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      DFP.FirstLeg.spectralFactors ε p h =
        independentRadiusFirstSpectral ((ε, p, h), ε ^ 2))
    (gradient_transport : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      DFP.FirstLeg.gradientFactors ε p h =
        independentRadiusFirstGradient ((ε, p, h), ε ^ 2))
    (independent_germ : HasQuadraticGerm
      (fun ε : ℝ ↦
        (independentRadiusSecondGradient ((ε, p, h), ε ^ 2)).1)
      1 0 0)
    (regularity : ContDiffAt ℝ 3
      (fun ε : ℝ ↦ lowGradientFactor (ε, p, h)) 0) :
    LowGradientIndependentRadiusScaleCertificate p h :=
  { spectral_transport := spectral_transport
    gradient_transport := gradient_transport
    independent_germ := independent_germ
    regularity := regularity }

/-- Eventual transport of the first-leg spectral and gradient factors along the
independent-radius path with radius `ε ^ 2`, together with `C³` regularity of the
low-gradient scale slice at zero, gives a scale certificate. The quadratic germ
comes from the independent-radius substitution. -/
theorem LowGradientIndependentRadiusScaleCertificate.ofTransports
    {p h : ℝ}
    (hSpectral : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      DFP.FirstLeg.spectralFactors ε p h =
        independentRadiusFirstSpectral ((ε, p, h), ε ^ 2))
    (hGradient : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      DFP.FirstLeg.gradientFactors ε p h =
        independentRadiusFirstGradient ((ε, p, h), ε ^ 2))
    (hregular : ContDiffAt ℝ 3
      (fun ε : ℝ ↦ lowGradientFactor (ε, p, h)) 0) :
    LowGradientIndependentRadiusScaleCertificate p h :=
  LowGradientIndependentRadiusScaleCertificate.ofFields hSpectral hGradient
    (independentRadiusSecondGradientLow_scale_quadraticGerm p h) hregular

/-- The factor-transport certificate forces the pure second signed-scale jet of the
low second-leg factor to vanish. -/
theorem LowGradientIndependentRadiusScaleCertificate.pureSecondScaleJet
    {p h : ℝ}
    (certificate : LowGradientIndependentRadiusScaleCertificate p h) :
    iteratedFDeriv ℝ 2
      (fun ε : ℝ ↦ lowGradientFactor (ε, p, h)) 0 = 0 := by
  have hcontinuous : ContinuousAt
      (fun ε : ℝ ↦ lowGradientFactor (ε, p, h)) 0 :=
    certificate.regularity.continuousAt
  have hgerm := lowGradientFactor_quadraticGerm_of_eventualFactorTransport
    p h 1 0 0 certificate.spectral_transport certificate.gradient_transport
    certificate.independent_germ hcontinuous
  have hsecond := HasQuadraticGerm.iteratedDeriv_two_eq_of_contDiffAt
    hgerm certificate.regularity
  have hsecondZero : iteratedDeriv 2
      (fun ε : ℝ ↦ lowGradientFactor (ε, p, h)) 0 = 0 := by
    simpa using hsecond
  apply ContinuousMultilinearMap.ext_ring
  simpa only [iteratedDeriv_eq_iteratedFDeriv, zero_apply] using hsecondZero

/-- An eventual family of factor-transport certificates yields scalar second-scale
stationarity for the transverse Fréchet-derivative family. -/
theorem
    lowGradientTransverseFDerivFamily_scalar_secondScale_eventually_of_independentRadiusCertificate
    (hcertificate : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      LowGradientIndependentRadiusScaleCertificate z.1 z.2) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), ∀ w : ℝ × ℝ,
      HasDerivAt
        (fun ε : ℝ ↦ deriv
          (fun t : ℝ ↦
            (lowGradientTransverseFDerivFamily z t) w) ε)
        0 0 := by
  have hscale : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2
        (fun ε : ℝ ↦ lowGradientFactor (ε, z)) 0 = 0 := by
    filter_upwards [hcertificate] with z hz
    exact hz.pureSecondScaleJet
  exact secondScaleTransverseStationarity
    hscale

/-- If the first-leg factor transports and `C³` regularity of the low-gradient scale slice
hold eventually near `(2, 1)`, the transverse Fréchet-derivative family has zero second
signed-scale derivative at zero in every scalar direction, eventually near the same point. -/
theorem lowGradientTransverse_scalar_secondScale_eventually_of_transports
    (hSpectral : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
        DFP.FirstLeg.spectralFactors ε z.1 z.2 =
          independentRadiusFirstSpectral ((ε, z.1, z.2), ε ^ 2))
    (hGradient : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
        DFP.FirstLeg.gradientFactors ε z.1 z.2 =
          independentRadiusFirstGradient ((ε, z.1, z.2), ε ^ 2))
    (hregular : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      ContDiffAt ℝ 3
        (fun ε : ℝ ↦ lowGradientFactor (ε, z.1, z.2)) 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), ∀ w : ℝ × ℝ,
      HasDerivAt
        (fun ε : ℝ ↦ deriv
          (fun t : ℝ ↦ (lowGradientTransverseFDerivFamily z t) w) ε)
        0 0 := by
  have hcertificate : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      LowGradientIndependentRadiusScaleCertificate z.1 z.2 := by
    filter_upwards [hSpectral, hGradient, hregular] with z hzSpectral hzGradient hzregular
    exact LowGradientIndependentRadiusScaleCertificate.ofTransports
      hzSpectral hzGradient hzregular
  exact
    lowGradientTransverseFDerivFamily_scalar_secondScale_eventually_of_independentRadiusCertificate
      hcertificate

/-- The pure second signed-scale iterated derivative of the low second-leg gradient factor
vanishes throughout a neighborhood of the positive transverse base point `(2, 1)`. -/
theorem lowGradientFactor_scale_iteratedFDeriv_two_eventually_eq_zero :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2
        (fun ε : ℝ ↦ lowGradientFactor (ε, z)) 0 = 0 := by
  -- eventual side conditions from continuity of the coordinate projections
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), (0 : ℝ) < z.2 := by
    have hsnd : ContinuousAt (fun z : ℝ × ℝ ↦ z.2) ((2, 1) : ℝ × ℝ) := by fun_prop
    have hbase : (0 : ℝ) < 1 := by norm_num
    exact hsnd.eventually (eventually_gt_nhds hbase)
  have hne : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), (z.1 + 1) / 3 ≠ 0 := by
    have hval : ContinuousAt (fun z : ℝ × ℝ ↦ (z.1 + 1) / 3) ((2, 1) : ℝ × ℝ) := by
      fun_prop
    have hbase : (((2 : ℝ) + 1) / 3) ≠ 0 := by norm_num
    have hnhds : ∀ᶠ y : ℝ in 𝓝 (((2 : ℝ) + 1) / 3), y ≠ 0 :=
      eventually_ne_nhds hbase
    exact hval.eventually hnhds
  -- eventual analyticity of the slice, giving the required `C³` regularity
  have hanalytic : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      AnalyticAt ℝ lowGradientFactor ((0 : ℝ), z) := by
    have hslice : ContinuousAt (fun z : ℝ × ℝ ↦ ((0 : ℝ), z)) ((2, 1) : ℝ × ℝ) := by
      fun_prop
    exact hslice.eventually lowGradientFactor_analyticAt.eventually_analyticAt
  filter_upwards [hpos, hne, hanalytic] with z hz2 hzne hzf
  have hregular : ContDiffAt ℝ 3 (fun r : ℝ ↦ lowGradientFactor (r, z.1, z.2)) 0 :=
    lowGradientFactor_contDiffAt_scale_of_analytic hzf
  have hsecond : iteratedDeriv 2
      (fun r : ℝ ↦ lowGradientFactor (r, z.1, z.2)) 0 = 0 :=
    lowGradientFactor_scale_iteratedDeriv_two_eq_zero z.1 z.2 hz2 hzne hregular
  exact DFP.Calculus.iteratedFDeriv_two_eq_zero_of_iteratedDeriv_two_eq_zero hsecond

/-- The scalar pure second signed-scale derivative of the low second-leg gradient factor
vanishes throughout a neighborhood of the positive transverse base point. -/
theorem lowGradientFactor_scale_secondDeriv_eventually_eq_zero :
    ∀ᶠ z : ℝ × ℝ in nhds ((2, 1) : ℝ × ℝ),
      iteratedDeriv 2 (fun r : ℝ ↦ lowGradientFactor (r, z.1, z.2)) 0 = 0 := by
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), (0 : ℝ) < z.2 := by
    have hsnd : ContinuousAt (fun z : ℝ × ℝ ↦ z.2) ((2, 1) : ℝ × ℝ) := by fun_prop
    have hbase : (0 : ℝ) < 1 := by norm_num
    exact hsnd.eventually (eventually_gt_nhds hbase)
  have hne : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ), (z.1 + 1) / 3 ≠ 0 := by
    have hval : ContinuousAt (fun z : ℝ × ℝ ↦ (z.1 + 1) / 3) ((2, 1) : ℝ × ℝ) := by
      fun_prop
    have hbase : (((2 : ℝ) + 1) / 3) ≠ 0 := by norm_num
    have hnhds : ∀ᶠ y : ℝ in 𝓝 (((2 : ℝ) + 1) / 3), y ≠ 0 :=
      eventually_ne_nhds hbase
    exact hval.eventually hnhds
  have hanalytic : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      AnalyticAt ℝ lowGradientFactor ((0 : ℝ), z) := by
    have hslice : ContinuousAt (fun z : ℝ × ℝ ↦ ((0 : ℝ), z)) ((2, 1) : ℝ × ℝ) := by
      fun_prop
    exact hslice.eventually lowGradientFactor_analyticAt.eventually_analyticAt
  filter_upwards [hpos, hne, hanalytic] with z hz2 hzne hzf
  have hregular : ContDiffAt ℝ 3 (fun r : ℝ ↦ lowGradientFactor (r, z.1, z.2)) 0 :=
    lowGradientFactor_contDiffAt_scale_of_analytic hzf
  exact lowGradientFactor_scale_iteratedDeriv_two_eq_zero z.1 z.2 hz2 hzne hregular

/-- The transverse Fréchet-derivative family has zero scalar second-scale derivative
throughout a neighborhood of the positive transverse base point. -/
theorem lowGradientTransverseFDerivFamily_scalar_secondScale_eventually :
    ∀ᶠ z : ℝ × ℝ in nhds ((2, 1) : ℝ × ℝ), ∀ w : ℝ × ℝ,
      HasDerivAt
        (fun ε : ℝ ↦ deriv
          (fun t : ℝ ↦ (lowGradientTransverseFDerivFamily z t) w) ε) 0 0 :=
  secondScaleTransverseStationarity
    lowGradientFactor_scale_iteratedFDeriv_two_eventually_eq_zero

/-!
# Second-scale stationarity of the low second-leg gradient factor

This module records the vanishing second scale derivative of the low second-leg gradient factor
near the positive transverse base point and the resulting scalar stationarity of the transverse
Fréchet-derivative family.  It is kept separate from `SecondLeg.lean` to avoid an import cycle.
-/

end DFP.SecondLeg
