/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.PeanoComparison
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ScaleStationarityNeighborhood
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseSourceCertificate
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicJet

public section

noncomputable section

open Filter
open scoped Topology

universe u

namespace DFP.SecondLeg

/-!
# Scale-jet certificates for the transverse low-gradient factor

The source calculation may expose the transverse derivative either directly as a bounded
`ε³` factorization or through the numerator and denominator derivative data in
`LowGradientTransverseSourceCertificate`.  This module converts either interface into the
first and second scale-jet vanishings used by the finite Taylor estimate.
-/

/-- An eventual cubic scale factorization of the transverse derivative near `(0, 2, 1)`,
with coefficient `Q` eventually bounded in norm by `C`. -/
structure LowGradientTransverseScaleFactorizationCertificate
    (Q : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (C : ℝ) : Prop where
  factorization : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
    lowGradientTransverseFDerivFamily x.2 x.1 =
      x.1 ^ (3 : ℕ) • Q x
  coefficient_bound : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
    ‖Q x‖ ≤ C

/-- A local cubic factorization certificate is determined by its factorization and
coefficient-bound fields. -/
def LowGradientTransverseScaleFactorizationCertificate.ofFields
    {Q : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (factorization : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      lowGradientTransverseFDerivFamily x.2 x.1 =
        x.1 ^ (3 : ℕ) • Q x)
    (coefficient_bound : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖Q x‖ ≤ C) :
    LowGradientTransverseScaleFactorizationCertificate Q C :=
  { factorization, coefficient_bound }

/-- A bounded cubic scale factorization gives an `O(ε³)` estimate at scale zero
for all transverse slices sufficiently close to `(2, 1)`. -/
theorem LowGradientTransverseScaleFactorizationCertificate.eventually_isBigO_cube
    {Q : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (certificate : LowGradientTransverseScaleFactorizationCertificate Q C) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      lowGradientTransverseFDerivFamily z =O[𝓝 0]
        fun ε : ℝ ↦ ε ^ (3 : ℕ) := by
  have hproduct := certificate.factorization.and certificate.coefficient_bound
  rw [nhds_prod_eq] at hproduct
  rcases Filter.eventually_prod_iff.mp hproduct with
    ⟨scaleGood, hscale, transverseGood, htransverse, hrect⟩
  filter_upwards [htransverse] with z hz
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hscale] with ε hε
  have hdata := hrect hε hz
  rw [hdata.1, norm_smul]
  calc
    ‖ε ^ (3 : ℕ)‖ * ‖Q (ε, z)‖ ≤ ‖ε ^ (3 : ℕ)‖ * C :=
      mul_le_mul_of_nonneg_left hdata.2 (norm_nonneg _)
    _ = C * ‖ε ^ (3 : ℕ)‖ := by ring

/-- For transverse parameters sufficiently close to `(2, 1)`, the transverse derivative family
is twice continuously differentiable at scale zero. -/
theorem lowGradientTransverseFDerivFamily_eventually_contDiffAt_two :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      ContDiffAt ℝ 2 (lowGradientTransverseFDerivFamily z) 0 := by
  have hthreeFinite :
      (3 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    norm_num
  have hsliceContinuous : ContinuousAt
      (fun z : ℝ × ℝ ↦ (z, (0 : ℝ))) ((2, 1) : ℝ × ℝ) :=
    continuousAt_id.prodMk continuousAt_const
  have hjoint : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      ContDiffAt ℝ 3
        (Function.uncurry lowGradientTransverseFDerivFamily) (z, 0) :=
    hsliceContinuous.eventually
      (lowGradientTransverseFDerivFamily_contDiffAt.eventually hthreeFinite)
  have htwoLeThree : (2 : WithTop ℕ∞) ≤ 3 := by
    norm_num
  filter_upwards [hjoint] with z hz
  have hscalePath : ContDiffAt ℝ 3 (fun ε : ℝ ↦ (z, ε)) 0 := by
    fun_prop
  have hsliceThree :
      ContDiffAt ℝ 3 (lowGradientTransverseFDerivFamily z) 0 := by
    have hcomp := hz.comp 0 hscalePath
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp
  exact hsliceThree.of_le htwoLeThree

/-- Under a bounded cubic scale factorization, the first and second iterated Fréchet derivatives
in scale vanish at zero for transverse parameters sufficiently close to `(2, 1)`. -/
theorem LowGradientTransverseScaleFactorizationCertificate.firstSecondScaleJet
    {Q : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (certificate : LowGradientTransverseScaleFactorizationCertificate Q C) :
    (∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0) ∧
    (∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0) := by
  have hcubic := certificate.eventually_isBigO_cube
  have hregular := lowGradientTransverseFDerivFamily_eventually_contDiffAt_two
  have hboth : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0 ∧
        iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0 := by
    filter_upwards [hregular, hcubic] with z hzRegular hzCubic
    exact FiniteTaylorJet.firstSecondIteratedFDeriv_eq_zero_of_isBigO_cube
      hzRegular hzCubic
  constructor
  · exact hboth.mono fun _ hz ↦ hz.1
  · exact hboth.mono fun _ hz ↦ hz.2

/-- A bounded cubic scale factorization yields a uniform cubic norm bound on the transverse
derivative of the low gradient factor near `(0, 2, 1)` via vanishing first and second scale jets. -/
theorem LowGradientTransverseScaleFactorizationCertificate.normBound
    {Q : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (certificate : LowGradientTransverseScaleFactorizationCertificate Q C) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  rcases certificate.firstSecondScaleJet with ⟨hfirst, hsecond⟩
  exact lowGradientFactorTransverseFDeriv_norm_bound_of_firstSecondScaleJet
    hfirst hsecond

/-- Near `(0, 2, 1)`, the frame and the numerator and denominator derivative data, together
with denominator nonvanishing, express the transverse derivative as the cube of the scale
times the quotient derivative. -/
theorem lowGradientTransverseFDerivFamily_factorization_of_sourceCertificate
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (source : LowGradientTransverseSourceCertificate
      ((0, 2, 1) : ℝ × ℝ × ℝ) A B C) :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      lowGradientTransverseFDerivFamily x.2 x.1 =
        x.1 ^ (3 : ℕ) •
          transverseQuotientDerivative
            (lowGradientTransverseNumerator x)
            (lowGradientTransverseDenominator x) (A x) (B x) := by
  filter_upwards [source.frame, source.numerator, source.denominator,
    source.denominator_ne] with x hframe hnum hden hdenNe
  simpa only [lowGradientTransverseFDerivFamily] using
    lowGradientTransverseFDeriv_of_frame_certificates
      hframe hnum hden hdenNe

/-- The frame and quotient derivative data give a cubic scale factorization near `(0, 2, 1)`.
The coefficient-bound field provides the eventual norm bound by `C` on the quotient derivative. -/
theorem LowGradientTransverseSourceCertificate.toScaleFactorizationCertificate
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (source : LowGradientTransverseSourceCertificate
      ((0, 2, 1) : ℝ × ℝ × ℝ) A B C) :
    LowGradientTransverseScaleFactorizationCertificate
      (fun x : ℝ × ℝ × ℝ ↦
        transverseQuotientDerivative
          (lowGradientTransverseNumerator x)
          (lowGradientTransverseDenominator x) (A x) (B x)) C := by
  constructor
  · exact lowGradientTransverseFDerivFamily_factorization_of_sourceCertificate source
  · exact source.coefficient_bound

/-- The frame and bounded quotient derivative data imply that the first and second iterated
Fréchet derivatives in scale vanish at zero for transverse parameters sufficiently close to `(2, 1)`. -/
theorem LowGradientTransverseSourceCertificate.firstSecondScaleJet
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (source : LowGradientTransverseSourceCertificate
      ((0, 2, 1) : ℝ × ℝ × ℝ) A B C) :
    (∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0) ∧
    (∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0) := by
  exact source.toScaleFactorizationCertificate.firstSecondScaleJet

/-- The first and second normalized Taylor coefficients in scale at zero vanish for
transverse parameters sufficiently close to `(2, 1)`. -/
structure LowGradientTransverseScaleTaylorCertificate : Prop where
  first_scale_coefficient :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      (FiniteTaylorJet.ofFunction ℝ 2
        (lowGradientTransverseFDerivFamily z) 0).scalarCoeff (1 : Fin 3) = 0
  second_scale_coefficient :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      (FiniteTaylorJet.ofFunction ℝ 2
        (lowGradientTransverseFDerivFamily z) 0).scalarCoeff (2 : Fin 3) = 0

/-- Vanishing of the first and second iterated Fréchet derivatives in scale at zero
near `(2, 1)` gives vanishing of both normalized Taylor coefficients. -/
def LowGradientTransverseScaleTaylorCertificate.ofFirstSecondScaleJet
    (hfirst : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0)
    (hsecond : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0) :
    LowGradientTransverseScaleTaylorCertificate := by
  constructor
  · filter_upwards [hfirst] with z hz
    rw [FiniteTaylorJet.scalarCoeff_ofFunction, iteratedDeriv_eq_iteratedFDeriv]
    change ((1 : ℕ).factorial : ℝ)⁻¹ •
      (iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0) (fun _ ↦ 1) = 0
    rw [hz, zero_apply, smul_zero]
  · filter_upwards [hsecond] with z hz
    rw [FiniteTaylorJet.scalarCoeff_ofFunction, iteratedDeriv_eq_iteratedFDeriv]
    change ((2 : ℕ).factorial : ℝ)⁻¹ •
      (iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0) (fun _ ↦ 1) = 0
    rw [hz, zero_apply, smul_zero]

/-- If the normalized quadratic scale coefficient of the low-gradient transverse derivative
vanishes at scale zero near `(2, 1)`, so does its second iterated Fréchet derivative in scale. -/
theorem lowGradientTransverse_secondScaleJet_of_coeff
    (hsecondCoefficient : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      (FiniteTaylorJet.ofFunction ℝ 2
        (lowGradientTransverseFDerivFamily z) 0).scalarCoeff (2 : Fin 3) = 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0 := by
  filter_upwards [hsecondCoefficient] with z hz
  have hindex : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [← hindex]
  exact FiniteTaylorJet.iteratedFDeriv_eq_zero_of_scalarCoeff_eq_zero hz

/-- The first and second normalized coefficient identities imply vanishing of the
corresponding iterated Fréchet derivatives in scale at zero near `(2, 1)`. -/
theorem LowGradientTransverseScaleTaylorCertificate.firstSecondScaleJet
    (certificate : LowGradientTransverseScaleTaylorCertificate) :
    (∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0) ∧
    (∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0) := by
  have hfirst : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0 := by
    filter_upwards [certificate.first_scale_coefficient] with z hz
    have hindex : (((1 : Fin 3) : ℕ)) = 1 := rfl
    rw [← hindex]
    exact FiniteTaylorJet.iteratedFDeriv_eq_zero_of_scalarCoeff_eq_zero hz
  exact ⟨hfirst, lowGradientTransverse_secondScaleJet_of_coeff
    certificate.second_scale_coefficient⟩

/-- If the normalized quadratic scale coefficient of the low-gradient transverse derivative
vanishes at scale zero near `(2, 1)`, scale stationarity yields a uniform cubic norm bound
on the transverse derivative near `(0, 2, 1)`. -/
theorem lowGradientTransverse_cubicBound_of_secondScaleCoeff
    (hsecondCoefficient : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      (FiniteTaylorJet.ofFunction ℝ 2
        (lowGradientTransverseFDerivFamily z) 0).scalarCoeff (2 : Fin 3) = 0) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  exact lowGradientFactorTransverseFDeriv_norm_bound_of_secondScaleJet
    (lowGradientTransverse_secondScaleJet_of_coeff hsecondCoefficient)

/-- The transverse derivative divided by the cube of the scale, extended by zero at scale zero. -/
def lowGradientTransverseScaleCubicQuotient
    (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  if x.1 = 0 then 0
  else (x.1 ^ (3 : ℕ))⁻¹ • lowGradientTransverseFDerivFamily x.2 x.1

/-- When the first transverse coordinate is positive, multiplying the cubic quotient by
the cube of the scale recovers the transverse derivative, including at scale zero. -/
theorem lowGradientTransverseFDerivFamily_eq_cube_smul_scaleCubicQuotient
    (x : ℝ × ℝ × ℝ) (hpositive : 0 < x.2.1) :
    lowGradientTransverseFDerivFamily x.2 x.1 =
      x.1 ^ (3 : ℕ) • lowGradientTransverseScaleCubicQuotient x := by
  by_cases hscale : x.1 = 0
  · rw [hscale]
    rw [lowGradientTransverseFDerivFamily_zeroScale x.2 hpositive,
      lowGradientTransverseScaleCubicQuotient, ite_eq_left hscale, smul_zero]
  · have hcube : x.1 ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hscale
    rw [lowGradientTransverseScaleCubicQuotient, ite_eq_right hscale, smul_smul,
      mul_inv_cancel₀ hcube, one_smul]

/-- A pointwise cubic bound with nonnegative constant `C` bounds the norm of the
zero-extended cubic quotient by `C`. -/
theorem lowGradientTransverseScaleCubicQuotient_norm_le
    {x : ℝ × ℝ × ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ‖lowGradientTransverseFDerivFamily x.2 x.1‖ ≤
      C * ‖x.1 ^ (3 : ℕ)‖) :
    ‖lowGradientTransverseScaleCubicQuotient x‖ ≤ C := by
  by_cases hscale : x.1 = 0
  · rw [lowGradientTransverseScaleCubicQuotient, ite_eq_left hscale, norm_zero]
    exact hC
  · have hcube : x.1 ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hscale
    have hnorm : 0 < ‖x.1 ^ (3 : ℕ)‖ := norm_pos_iff.mpr hcube
    rw [lowGradientTransverseScaleCubicQuotient, ite_eq_right hscale, norm_smul,
      norm_inv, inv_mul_eq_div]
    exact (div_le_iff₀ hnorm).2 hbound

/-- If the first and second scale derivatives vanish at zero near `(2, 1)`, the cubic
quotient gives an eventual factorization with a positive uniform norm bound near `(0, 2, 1)`. -/
theorem exists_scaleFactorization_of_firstSecondScaleJet
    (hfirst : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 1 (lowGradientTransverseFDerivFamily z) 0 = 0)
    (hsecond : ∀ᶠ z : ℝ × ℝ in 𝓝 ((2, 1) : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (lowGradientTransverseFDerivFamily z) 0 = 0) :
    ∃ C > 0, LowGradientTransverseScaleFactorizationCertificate
      lowGradientTransverseScaleCubicQuotient C := by
  obtain ⟨C, hC, hbound⟩ :=
    lowGradientFactorTransverseFDeriv_norm_bound_of_firstSecondScaleJet
      hfirst hsecond
  have htwoPositive : (0 : ℝ) < 2 := by
    norm_num
  have hpositive : ∀ᶠ x : ℝ × ℝ × ℝ in
      𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), 0 < x.2.1 := by
    exact (continuousAt_snd.fst).eventually (Ioi_mem_nhds htwoPositive)
  have hfactorization : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      lowGradientTransverseFDerivFamily x.2 x.1 =
        x.1 ^ (3 : ℕ) • lowGradientTransverseScaleCubicQuotient x := by
    filter_upwards [hpositive] with x hx
    exact lowGradientTransverseFDerivFamily_eq_cube_smul_scaleCubicQuotient x hx
  have hcoefficientBound : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖lowGradientTransverseScaleCubicQuotient x‖ ≤ C := by
    filter_upwards [hbound] with x hx
    exact lowGradientTransverseScaleCubicQuotient_norm_le hC.le hx
  exact ⟨C, hC, LowGradientTransverseScaleFactorizationCertificate.ofFields
    hfactorization hcoefficientBound⟩

/-- Vanishing of both normalized scale coefficients gives a bounded cubic factorization
near `(0, 2, 1)` with the zero-extended cubic quotient as coefficient. -/
theorem LowGradientTransverseScaleTaylorCertificate.existsScaleFactorizationCertificate
    (certificate : LowGradientTransverseScaleTaylorCertificate) :
    ∃ C > 0, LowGradientTransverseScaleFactorizationCertificate
      lowGradientTransverseScaleCubicQuotient C := by
  rcases certificate.firstSecondScaleJet with ⟨hfirst, hsecond⟩
  exact exists_scaleFactorization_of_firstSecondScaleJet
    hfirst hsecond

/-- Vanishing of the first and second normalized Taylor coefficients at scale zero for
transverse parameters near `(2, 1)` gives a uniform bound on the low-gradient transverse
derivative norm by a positive multiple of the absolute cubed scale near `(0, 2, 1)`. -/
theorem LowGradientTransverseScaleTaylorCertificate.normBound
    (certificate : LowGradientTransverseScaleTaylorCertificate) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  obtain ⟨C, hC, hcertificate⟩ :=
    certificate.existsScaleFactorizationCertificate
  exact hcertificate.normBound

end DFP.SecondLeg
