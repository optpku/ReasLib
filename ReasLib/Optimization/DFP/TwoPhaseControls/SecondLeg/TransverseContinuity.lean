/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.ProdSlice
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicConcrete
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseDerivativeConcrete
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseFactorization
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseSourceCertificate

/-!
# Continuous cubic coefficients for the transverse low-gradient derivative

A local quotient formula for the low second-leg gradient factor gives a signed
cubic factorization of its transverse derivative when the numerator and denominator
derivatives each have that factor. The certificate records continuity of their
coefficient maps at `(0, 2, 1)`. The quotient rule then gives a continuous
coefficient for the resulting factorization, yielding a uniform bound by a
constant times the absolute cube of the signed scale.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-- A local quotient identity for the low second-leg gradient factor, with explicit signed
cubic formulas for the transverse derivatives of the numerator and denominator and
coefficient maps `A` and `B` continuous at `(0, 2, 1)`. -/
structure LowGradientTransverseContinuousSourceCertificate
    (A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ) : Prop where
  quotient_identity :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      (gradientFactors x.1 x.2.1 x.2.2).1 =
        lowGradientTransverseNumerator x / lowGradientTransverseDenominator x
  numerator_derivative :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      fderiv ℝ
          (fun z : ℝ × ℝ ↦ lowGradientTransverseNumerator (x.1, z.1, z.2))
          x.2 =
        x.1 ^ (3 : ℕ) • A x
  denominator_derivative :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      fderiv ℝ
          (fun z : ℝ × ℝ ↦ lowGradientTransverseDenominator (x.1, z.1, z.2))
          x.2 =
        x.1 ^ (3 : ℕ) • B x
  numerator_coefficient_continuous :
    ContinuousAt A ((0, 2, 1) : ℝ × ℝ × ℝ)
  denominator_coefficient_continuous :
    ContinuousAt B ((0, 2, 1) : ℝ × ℝ × ℝ)

/-- An eventual quotient identity and eventual transverse derivative witnesses with cubic
scale factors give a continuous source certificate when the coefficient maps `A` and `B`
are continuous at `(0, 2, 1)`. -/
def LowGradientTransverseContinuousSourceCertificate.ofHasFDerivAt
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    (hquotient : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      (gradientFactors x.1 x.2.1 x.2.2).1 =
        lowGradientTransverseNumerator x / lowGradientTransverseDenominator x)
    (hnum : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      HasFDerivAt (fun z : ℝ × ℝ ↦ lowGradientTransverseNumerator (x.1, z.1, z.2))
        (x.1 ^ (3 : ℕ) • A x) x.2)
    (hden : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      HasFDerivAt (fun z : ℝ × ℝ ↦ lowGradientTransverseDenominator (x.1, z.1, z.2))
        (x.1 ^ (3 : ℕ) • B x) x.2)
    (hA : ContinuousAt A ((0, 2, 1) : ℝ × ℝ × ℝ))
    (hB : ContinuousAt B ((0, 2, 1) : ℝ × ℝ × ℝ)) :
    LowGradientTransverseContinuousSourceCertificate A B :=
  { quotient_identity := hquotient
    numerator_derivative := by
      filter_upwards [hnum] with x hx
      exact hx.fderiv
    denominator_derivative := by
      filter_upwards [hden] with x hx
      exact hx.fderiv
    numerator_coefficient_continuous := hA
    denominator_coefficient_continuous := hB }

/-- The eventual frame identities and signed cubic derivative witnesses in a transverse source
certificate give a continuous source certificate for the same coefficient maps `A` and `B`
when both maps are continuous at `(0, 2, 1)`. -/
theorem LowGradientTransverseSourceCertificate.toContinuous
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ} {C : ℝ}
    (source : LowGradientTransverseSourceCertificate
      ((0, 2, 1) : ℝ × ℝ × ℝ) A B C)
    (hA : ContinuousAt A ((0, 2, 1) : ℝ × ℝ × ℝ))
    (hB : ContinuousAt B ((0, 2, 1) : ℝ × ℝ × ℝ)) :
    LowGradientTransverseContinuousSourceCertificate A B := by
  have hquotient :
      ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
        (gradientFactors x.1 x.2.1 x.2.2).1 =
          lowGradientTransverseNumerator x / lowGradientTransverseDenominator x := by
    filter_upwards [source.frame] with x hframe
    have hframeAt := hframe x.2
    exact gradientFactors_low_eq_transverseQuotient_of_frame
      x hframeAt.coordinate hframeAt.frame_zero hframeAt.frame_one
  exact LowGradientTransverseContinuousSourceCertificate.ofHasFDerivAt
    hquotient source.numerator source.denominator hA hB

/-- The analytic low-gradient numerator is differentiable along the transverse slice
through every point sufficiently close to the canceled base `(0, 2, 1)`. -/
theorem eventually_lowGradientTransverseNumerator_differentiableAt :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      DifferentiableAt ℝ
        (fun z : ℝ × ℝ ↦ lowGradientTransverseNumerator (x.1, z.1, z.2)) x.2 := by
  filter_upwards [lowGradientTransverseNumerator_analyticAt.eventually_analyticAt] with x hx
  have hslice : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (x.1, z)) x.2 := by
    fun_prop
  exact hx.differentiableAt.comp x.2
    (f := fun z : ℝ × ℝ ↦ (x.1, z)) (g := lowGradientTransverseNumerator) hslice

/-- The analytic low-gradient denominator is differentiable along the transverse slice
through every point sufficiently close to the canceled base `(0, 2, 1)`. -/
theorem eventually_lowGradientTransverseDenominator_differentiableAt :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      DifferentiableAt ℝ
        (fun z : ℝ × ℝ ↦ lowGradientTransverseDenominator (x.1, z.1, z.2)) x.2 := by
  filter_upwards [lowGradientTransverseDenominator_analyticAt.eventually_analyticAt] with x hx
  have hslice : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (x.1, z)) x.2 := by
    fun_prop
  exact hx.differentiableAt.comp x.2
    (f := fun z : ℝ × ℝ ↦ (x.1, z)) (g := lowGradientTransverseDenominator) hslice

/-- A continuous certificate factors the low-gradient transverse derivative near
`(0, 2, 1)` as the signed cube of the scale times the explicit quotient coefficient. -/
theorem LowGradientTransverseContinuousSourceCertificate.eventually_factorization
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    (certificate : LowGradientTransverseContinuousSourceCertificate A B) :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      fderiv ℝ (fun z : ℝ × ℝ ↦ (gradientFactors x.1 z.1 z.2).1) x.2 =
        x.1 ^ (3 : ℕ) •
          transverseQuotientDerivative
            (lowGradientTransverseNumerator x)
            (lowGradientTransverseDenominator x) (A x) (B x) := by
  have hquotient :=
    Filter.EventuallyEq.eventually_prodSlice
      (f := fun x : ℝ × ℝ × ℝ ↦ (gradientFactors x.1 x.2.1 x.2.2).1)
      (g := fun x : ℝ × ℝ × ℝ ↦
        lowGradientTransverseNumerator x / lowGradientTransverseDenominator x)
      certificate.quotient_identity
  filter_upwards [hquotient,
    eventually_lowGradientTransverseNumerator_differentiableAt,
    eventually_lowGradientTransverseDenominator_differentiableAt,
    eventually_lowGradientTransverseDenominator_ne_zero,
    certificate.numerator_derivative,
    certificate.denominator_derivative] with x hquotient hnumDiff hdenDiff hdenNe hnum hden
  have hnumHas : HasFDerivAt
      (fun z : ℝ × ℝ ↦ lowGradientTransverseNumerator (x.1, z.1, z.2))
      (x.1 ^ (3 : ℕ) • A x) x.2 := by
    rw [← hnum]
    exact hnumDiff.hasFDerivAt
  have hdenHas : HasFDerivAt
      (fun z : ℝ × ℝ ↦ lowGradientTransverseDenominator (x.1, z.1, z.2))
      (x.1 ^ (3 : ℕ) • B x) x.2 := by
    rw [← hden]
    exact hdenDiff.hasFDerivAt
  rw [hquotient.fderiv_eq]
  exact fderiv_quotient_of_cubic_certificates hnumHas hdenHas hdenNe

/-- Continuity of the numerator and denominator coefficient maps and analyticity of the
quotient data imply continuity of the cubic quotient coefficient at `(0, 2, 1)`. -/
theorem LowGradientTransverseContinuousSourceCertificate.quotientCoefficient_continuousAt
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    (certificate : LowGradientTransverseContinuousSourceCertificate A B) :
    ContinuousAt
      (fun x : ℝ × ℝ × ℝ ↦
        transverseQuotientDerivative
          (lowGradientTransverseNumerator x)
          (lowGradientTransverseDenominator x) (A x) (B x))
      ((0, 2, 1) : ℝ × ℝ × ℝ) := by
  have hnum := lowGradientTransverseNumerator_analyticAt.continuousAt
  have hden := lowGradientTransverseDenominator_analyticAt.continuousAt
  have hdenNe : lowGradientTransverseDenominator
      ((0, 2, 1) : ℝ × ℝ × ℝ) ≠ 0 := by
    rw [lowGradientTransverseDenominator_base]
    norm_num
  have hdenPowNe : lowGradientTransverseDenominator
      ((0, 2, 1) : ℝ × ℝ × ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hdenNe
  have hinverse := (hden.inv₀ hdenNe).smul
    certificate.numerator_coefficient_continuous
  have hquotient := (hnum.div (hden.pow 2) hdenPowNe).smul
    certificate.denominator_coefficient_continuous
  unfold transverseQuotientDerivative
  exact hinverse.sub hquotient

/-- The continuous cubic formulas for the numerator and denominator derivatives give a
positive constant bounding the low-gradient transverse derivative norm by a multiple
of the absolute cubed scale near `(0, 2, 1)`. -/
theorem LowGradientTransverseContinuousSourceCertificate.normBound
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    (certificate : LowGradientTransverseContinuousSourceCertificate A B) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  exact lowGradientTransverseFDeriv_norm_le_of_cubic_factorization
    certificate.eventually_factorization certificate.quotientCoefficient_continuousAt

/-- A transverse source certificate whose numerator and denominator coefficient maps are
continuous at `(0, 2, 1)` gives a uniform bound on the low-gradient transverse derivative
norm by a positive multiple of the absolute cubed scale near that point. -/
theorem LowGradientTransverseSourceCertificate.normBound_of_continuous
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ} {C : ℝ}
    (source : LowGradientTransverseSourceCertificate
      ((0, 2, 1) : ℝ × ℝ × ℝ) A B C)
    (hA : ContinuousAt A ((0, 2, 1) : ℝ × ℝ × ℝ))
    (hB : ContinuousAt B ((0, 2, 1) : ℝ × ℝ × ℝ)) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  exact (source.toContinuous hA hB).normBound

end DFP.SecondLeg
