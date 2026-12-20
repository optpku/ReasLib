/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleQuadraticGerm
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseDerivativeConcrete

public section

noncomputable section

/-!
# Scale-chart certificates for second-leg gradient factors

A scale-chart certificate records component quadratic germs, output-coordinate identities,
and transverse-frame evidence needed to transfer a chart calculation to the low gradient factor.
-/

namespace DFP.SecondLeg

open DFP.TwoLeg.Mixed

/-- Supporting fact: a public certificate identifies the output coordinates with a
signed-scale low chart and records the component quadratic germs used by that chart. -/
structure LowGradientScaleChartCertificate
    (p h : ℝ)
    (radius metricA metricC metricD gradientQ gradientV : ℝ → ℝ)
    (a₀ a₁ a₂ c₀ c₁ c₂ d₁ d₂ q₁ q₂ v₀ v₁ v₂ : ℝ) : Prop where
  radius_germ : HasQuadraticGerm radius 0 1 0
  metricA_germ : HasQuadraticGerm metricA a₀ a₁ a₂
  metricC_germ : HasQuadraticGerm metricC c₀ c₁ c₂
  metricD_germ : HasQuadraticGerm metricD 1 d₁ d₂
  gradientQ_germ : HasQuadraticGerm gradientQ 1 q₁ q₂
  gradientV_germ : HasQuadraticGerm gradientV v₀ v₁ v₂
  radius_identity : ∀ r : ℝ, radius r = r
  metricA_output : ∀ r : ℝ,
    outputMetric r p h 0 0 = r ^ 4 * metricA r
  metricC_output : ∀ r : ℝ,
    outputMetric r p h 0 1 = r ^ 2 * metricC r
  metricD_output : ∀ r : ℝ,
    outputMetric r p h 1 1 = metricD r
  gradientQ_output : ∀ r : ℝ,
    outputGradient r p h 0 = gradientQ r
  gradientV_output : ∀ r : ℝ,
    outputGradient r p h 1 = r ^ 2 * gradientV r
  frame_certificate : ∀ r : ℝ,
    LowGradientTransverseFrameCertificate (r, p, h)

/-- The radius component of a scale-chart certificate has the normalized quadratic germ
`HasQuadraticGerm radius 0 1 0`. -/
def LowGradientScaleChartCertificate.radiusGerm
    {p h : ℝ}
    {radius metricA metricC metricD gradientQ gradientV : ℝ → ℝ}
    {a₀ a₁ a₂ c₀ c₁ c₂ d₁ d₂ q₁ q₂ v₀ v₁ v₂ : ℝ}
    (certificate : LowGradientScaleChartCertificate p h radius metricA metricC metricD
      gradientQ gradientV a₀ a₁ a₂ c₀ c₁ c₂ d₁ d₂ q₁ q₂ v₀ v₁ v₂) :
    HasQuadraticGerm radius 0 1 0 :=
  certificate.radius_germ


end DFP.SecondLeg
