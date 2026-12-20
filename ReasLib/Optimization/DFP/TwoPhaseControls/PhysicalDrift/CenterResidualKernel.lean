/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/CenterResidualKernelCertificate.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterResidual
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterResidualCertificate
import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.QuotientBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Continuous kernels for the center-drift residual

A center residual kernel certificate gives a jointly continuous kernel
on a closed parameter tube and factors the residual by the control scale
times the radius cubed wherever this weight is nonzero. The vanishing
identities extend the factorization across zero scale and radius.
The certificate gives a uniform weighted cubic bound and specifies the
kernel values that fill in the residual quotient at zero weight.
-/

public section

noncomputable section

open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- The mixed cubic weight is the control scale times the cube of the radius. -/
@[expose]
def physicalCenterCubicWeight (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  θ.1 * r ^ (3 : ℕ)

/-- A kernel for the physical center residual on a closed parameter tube of positive radius.
The residual vanishes at zero control scale and equals the cubic weight times the kernel
where the scale and radius are nonzero. The kernel is jointly continuous on the tube. -/
structure CenterResidualKernelCertificate (β B : ℝ) where
  kernel : (ℝ × ℝ × ℝ) → ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  scale_zero : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0
  punctured_factorization : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
    physicalCenterResidual θ r =
      physicalCenterCubicWeight θ r • kernel θ r
  kernel_continuous : ContinuousOn
    (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ kernel z.1 z.2)
    (parameterSet β B ×ˢ Set.Icc (-radius) radius)

/-- Restrict a center residual kernel certificate to a positive radius no larger than
its original radius, preserving the kernel and the residual identities. -/
@[expose]
def CenterResidualKernelCertificate.restrictRadius
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B)
    (d : ℝ) (hd : 0 < d) (hle : d ≤ certificate.radius) :
    CenterResidualKernelCertificate β B where
  kernel := certificate.kernel
  radius := d
  radius_pos := hd
  scale_zero := certificate.scale_zero
  punctured_factorization := certificate.punctured_factorization
  kernel_continuous := by
    apply certificate.kernel_continuous.mono
    intro z hz
    exact ⟨hz.1, le_trans (neg_le_neg hle) hz.2.1, le_trans hz.2.2 hle⟩

/-- For a certified kernel, the physical center residual vanishes wherever the mixed cubic
weight is zero, by the zero-scale law and the unconditional zero-radius identity. -/
theorem CenterResidualKernelCertificate.residual_zero_of_weight_zero
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B)
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hweight : physicalCenterCubicWeight θ r = 0) :
    physicalCenterResidual θ r = 0 := by
  have hweight' : θ.1 * r ^ (3 : ℕ) = 0 := by
    simpa only [physicalCenterCubicWeight] using hweight
  rcases mul_eq_zero.mp hweight' with hθ | hrpow
  · exact certificate.scale_zero θ r hθ
  · have hr : r = 0 := by
      by_contra hr_ne
      exact (pow_ne_zero 3 hr_ne) hrpow
    rw [hr]
    simpa only [physicalCenterResidual] using centerResidual_zeroRadius θ

/-- The physical center residual equals the mixed cubic weight times its zero-filled
quotient at every parameter and radius when a kernel certificate is supplied. -/
theorem CenterResidualKernelCertificate.factorization
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B) :
    ∀ θ r,
      physicalCenterResidual θ r =
        physicalCenterCubicWeight θ r •
          centerBracketZeroFilledQuotient physicalCenterResidual θ r := by
  intro θ r
  by_cases hweight : physicalCenterCubicWeight θ r = 0
  · have hproduct : θ.1 * r ^ (3 : ℕ) = 0 := by
      simpa only [physicalCenterCubicWeight] using hweight
    rw [certificate.residual_zero_of_weight_zero θ r hweight]
    simp only [centerBracketZeroFilledQuotient, hproduct, ite_eq_left, smul_zero]
  · have hproduct : θ.1 * r ^ (3 : ℕ) ≠ 0 := by
      simpa only [physicalCenterCubicWeight] using hweight
    simp only [centerBracketZeroFilledQuotient, hproduct, ite_false,
      physicalCenterCubicWeight, smul_eq_mul]
    exact (mul_div_cancel₀ (physicalCenterResidual θ r) hproduct).symm

/-- A continuous kernel certificate gives a local uniform norm bound for the physical
center residual divided by the mixed cubic weight, with the quotient set to zero
where that weight vanishes. The bound is uniform over the parameter set and all
radii of sufficiently small absolute value. -/
theorem CenterResidualKernelCertificate.zeroFilledQuotient_uniformBound
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤ C := by
  let Q : (ℝ × ℝ × ℝ) → ℝ → ℝ :=
    centerBracketZeroFilledQuotient physicalCenterResidual
  have hzero : ∀ θ r, θ.1 * r ^ (3 : ℕ) = 0 → Q θ r = 0 := by
    intro θ r hweight
    simp only [Q, centerBracketZeroFilledQuotient, hweight, ite_eq_left]
  have hkernel : ∃ δ > 0,
      ContinuousOn
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ certificate.kernel z.1 z.2)
        (parameterSet β B ×ˢ Set.Icc (-δ) δ) ∧
      (∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        θ.1 * r ^ (3 : ℕ) ≠ 0 → Q θ r = certificate.kernel θ r) := by
    refine ⟨certificate.radius, certificate.radius_pos, certificate.kernel_continuous, ?_⟩
    intro θ hθ r hr hweight
    have hθ' : θ.1 ≠ 0 := by
      intro hθzero
      apply hweight
      simp [hθzero]
    have hr' : r ≠ 0 := by
      intro hrzero
      apply hweight
      simp [hrzero]
    have hpunctured := certificate.punctured_factorization θ r hθ' hr'
    simp only [Q, centerBracketZeroFilledQuotient, hweight, ite_false]
    rw [hpunctured]
    simp only [physicalCenterCubicWeight, smul_eq_mul]
    field_simp [hweight]
  exact exists_local_quotient_norm_bound_of_punctured_kernel
    β B Q certificate.kernel hkernel hzero

/-- A continuous kernel certificate gives a local uniform bound on the physical center
residual by a positive constant times the absolute scale and the cube of the absolute radius. -/
theorem CenterResidualKernelCertificate.uniformBound
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  let Q : (ℝ × ℝ × ℝ) → ℝ → ℝ :=
    centerBracketZeroFilledQuotient physicalCenterResidual
  obtain ⟨C, hC, δ, hδ, hQ⟩ := certificate.zeroFilledQuotient_uniformBound
  have hfactor : ∀ θ r,
      physicalCenterResidual θ r =
        (physicalCenterCubicWeight θ r) • Q θ r := by
    intro θ r
    exact certificate.factorization θ r
  have hbound := centerResidual_uniformBound_of_cubicFactorization
    (K := parameterSet β B) (Q := Q) hfactor ⟨C, hC, δ, hδ, hQ⟩
  simpa only [physicalCenterResidual, physicalCenterCubicWeight] using hbound

/-- The kernel-filled cubic quotient uses the certified kernel value where the cubic
weight vanishes and divides the physical center residual by the weight elsewhere. -/
@[expose]
def kernelFilledCubicQuotient
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B)
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  if physicalCenterCubicWeight θ r = 0 then
    certificate.kernel θ r
  else
    physicalCenterResidual θ r / physicalCenterCubicWeight θ r

/-- The filled cubic quotient equals the certified kernel where the weight vanishes,
including at zero radius and zero control scale. -/
theorem kernelFilledCubicQuotient_eq_kernel_of_weight_zero
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hweight : physicalCenterCubicWeight θ r = 0) :
    kernelFilledCubicQuotient certificate θ r = certificate.kernel θ r := by
  simp only [kernelFilledCubicQuotient, hweight, ite_eq_left]

/-- At nonzero cubic weight, the filled quotient is the physical center residual
divided by that weight. -/
theorem kernelFilledCubicQuotient_eq_residual_div_of_weight_ne_zero
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hweight : physicalCenterCubicWeight θ r ≠ 0) :
    kernelFilledCubicQuotient certificate θ r =
      physicalCenterResidual θ r / physicalCenterCubicWeight θ r := by
  simp only [kernelFilledCubicQuotient, hweight, ite_false]

/-- At nonzero control scale and radius, the cubic weight times the filled quotient
reconstructs the full-center displacement after subtracting the quadratic drift. -/
theorem CenterResidualKernelCertificate.source_punctured_factorization
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B) :
    ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • kernelFilledCubicQuotient certificate θ r := by
  intro θ r hθ hr
  have hweight : physicalCenterCubicWeight θ r ≠ 0 := by
    simp only [physicalCenterCubicWeight]
    exact mul_ne_zero hθ (pow_ne_zero 3 hr)
  change physicalCenterResidual θ r =
    physicalCenterCubicWeight θ r • kernelFilledCubicQuotient certificate θ r
  rw [kernelFilledCubicQuotient_eq_residual_div_of_weight_ne_zero certificate hweight,
    smul_eq_mul]
  exact (mul_div_cancel₀ (physicalCenterResidual θ r) hweight).symm

/-- On the strict interior of the certified parameter tube, the filled cubic quotient
equals the continuous kernel, including where the weight vanishes. -/
theorem CenterResidualKernelCertificate.source_quotient_eq_kernel
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B) :
    ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < certificate.radius →
      kernelFilledCubicQuotient certificate θ r = certificate.kernel θ r := by
  intro θ hθ r hr
  by_cases hweight : physicalCenterCubicWeight θ r = 0
  · exact kernelFilledCubicQuotient_eq_kernel_of_weight_zero certificate hweight
  · have hθne : θ.1 ≠ 0 := by
      intro hθzero
      apply hweight
      rw [physicalCenterCubicWeight, hθzero]
      simp
    have hrne : r ≠ 0 := by
      intro hrzero
      apply hweight
      rw [physicalCenterCubicWeight, hrzero]
      simp
    have hfactor := certificate.punctured_factorization θ r hθne hrne
    rw [kernelFilledCubicQuotient_eq_residual_div_of_weight_ne_zero
      certificate hweight, hfactor]
    simp only [smul_eq_mul]
    exact mul_div_cancel_left₀ (certificate.kernel θ r) hweight

/-- A denominator-cleared center residual kernel gives a quotient certificate with the same
kernel and radius. The kernel is continuous on the closed tube and agrees with the
filled cubic quotient on its strict interior. -/
@[expose]
noncomputable def CenterResidualKernelCertificate.toSourceCertificate
    {β B : ℝ} (certificate : CenterResidualKernelCertificate β B) :
    CenterResidualSourceCertificate β B
      (kernelFilledCubicQuotient certificate) :=
  { kernel := certificate.kernel
    radius := certificate.radius
    radius_pos := certificate.radius_pos
    scale_zero := certificate.scale_zero
    punctured_factorization := certificate.source_punctured_factorization
    kernel_continuous := certificate.kernel_continuous
    quotient_eq_kernel := certificate.source_quotient_eq_kernel }

/-- A quadratic raw bracket remainder gives the denominator-cleared cubic factorization
of the physical center residual at nonzero control scale and radius. -/
theorem centerResidual_factorization_of_rawBracketKernel
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hbracket : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      physicalCenterResidual θ r =
        physicalCenterCubicWeight θ r • K θ r := by
  intro θ r hθ hr
  obtain ⟨certificate, hkernel⟩ := hbracket θ r hθ hr
  exact certificate.centerResidual_eq_cubicKernel hkernel

/-- If the physical center residual vanishes at zero scale on `S`, it equals the cubic
weight times its zero-filled quotient throughout `S`, including at zero radius. -/
theorem centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_on
    (S : Set (ℝ × ℝ × ℝ))
    (hscale : ∀ θ ∈ S, ∀ r, θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ ∈ S, ∀ r,
      physicalCenterResidual θ r =
        physicalCenterCubicWeight θ r •
          centerBracketZeroFilledQuotient physicalCenterResidual θ r := by
  intro θ hθS r
  by_cases hweight : physicalCenterCubicWeight θ r = 0
  · have hweight' : θ.1 * r ^ (3 : ℕ) = 0 := by
      simpa only [physicalCenterCubicWeight] using hweight
    have hres : physicalCenterResidual θ r = 0 := by
      rcases mul_eq_zero.mp hweight' with hθ | hrpow
      · exact hscale θ hθS r hθ
      · have hr : r = 0 := by
          exact eq_zero_of_pow_eq_zero hrpow
        rw [hr]
        change
          (observableMap θ.1 (input θ 0)).fullCenterDisplacement 0 -
              centerDriftCoefficient θ * 0 ^ (2 : ℕ) = 0
        exact centerResidual_zeroRadius θ
    have hquot_zero :
        centerBracketZeroFilledQuotient physicalCenterResidual θ r = 0 := by
      simp only [centerBracketZeroFilledQuotient, hweight', ite_eq_left]
    rw [hres, hquot_zero]
    simp [hweight]
  · have hweight' : θ.1 * r ^ (3 : ℕ) ≠ 0 := by
      intro hzero
      apply hweight
      simpa only [physicalCenterCubicWeight] using hzero
    have hquot :
        centerBracketZeroFilledQuotient physicalCenterResidual θ r =
          physicalCenterResidual θ r / (θ.1 * r ^ (3 : ℕ)) := by
      simp only [centerBracketZeroFilledQuotient, hweight', ite_false]
    rw [hquot, smul_eq_mul]
    exact (mul_div_cancel₀ (physicalCenterResidual θ r) hweight').symm

/-- Global scale-zero vanishing gives the cubic factorization of the physical center
residual by its zero-filled quotient at every parameter and radius. -/
theorem centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_of_scaleZero
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ r,
      physicalCenterResidual θ r =
        physicalCenterCubicWeight θ r •
          centerBracketZeroFilledQuotient physicalCenterResidual θ r := by
  intro θ r
  exact centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_on
    Set.univ (fun η _ s hη ↦ hscale η s hη) θ (Set.mem_univ θ) r

/-- On a region with scale-zero vanishing, raw bracket witnesses with a quadratic
remainder on the punctured branch give the cubic kernel identity throughout the region. -/
theorem centerResidual_eq_cubicKernel_of_bracketCertificateCover
    {K W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨
        ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
          certificate.bracket 0 = W θ r)
    (hkernel : ∀ θ r, P θ r → θ.1 ≠ 0 → r ≠ 0 →
      W θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K θ r := by
  by_cases hθ : θ.1 = 0
  · have hres := hscale θ r hP hθ
    have hweight : physicalCenterCubicWeight θ r = 0 := by
      simp only [physicalCenterCubicWeight, hθ, zero_mul]
    rw [hres, hweight, zero_smul]
  · by_cases hr : r = 0
    · subst r
      have hres : physicalCenterResidual θ 0 = 0 := by
        simpa only [physicalCenterResidual] using centerResidual_zeroRadius θ
      rw [hres]
      simp [physicalCenterCubicWeight]
    · rcases hcover θ r hP with hθzero | hrzero | hcertificate
      · exact (hθ hθzero).elim
      · exact (hr hrzero).elim
      · obtain ⟨certificate, hbracket⟩ := hcertificate
        have hkernel' : certificate.bracket 0 - centerBracketCoefficient θ * r =
            r ^ 2 * K θ r := by
          rw [hbracket]
          exact hkernel θ r hP hθ hr
        exact certificate.centerResidual_eq_cubicKernel hkernel'

/-- A raw bracket cover with a quadratic remainder and scale-zero vanishing expresses
coordinate-zero displacement as quadratic drift plus the cubic kernel on the covered region. -/
theorem fullCenterDisplacement_zero_eq_drift_add_kernel_of_bracketCover
    {K W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨
        ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
          certificate.bracket 0 = W θ r)
    (hkernel : ∀ θ r, P θ r → θ.1 ≠ 0 → r ≠ 0 →
      W θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      centerDriftCoefficient θ * r ^ 2 +
        physicalCenterCubicWeight θ r • K θ r := by
  have hres := centerResidual_eq_cubicKernel_of_bracketCertificateCover
    hscale hcover hkernel hP
  unfold physicalCenterResidual at hres
  linarith

/-- Construct a center residual certificate from a quadratic raw bracket remainder at
nonzero scale and radius, global scale-zero vanishing, and continuity on the closed
parameter tube of the prescribed positive radius. -/
@[expose]
def CenterResidualKernelCertificate.of_rawBracketKernel
    {β B : ℝ}
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hbracket : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualKernelCertificate β B :=
  { kernel := K
    radius := radius
    radius_pos := hradius
    scale_zero := hscale
    punctured_factorization :=
      centerResidual_factorization_of_rawBracketKernel K hbracket
    kernel_continuous := hK }

/-- The local-cover quotient fills only the removable
branches with the supplied kernel, while retaining the raw residual quotient
on the punctured branch. -/
@[expose]
def centerResidualKernelFilledQuotient
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  if physicalCenterCubicWeight θ r = 0 then K θ r
  else centerBracketZeroFilledQuotient physicalCenterResidual θ r

/-- Global zero-scale vanishing factors the physical residual as the cubic weight times the
kernel-filled quotient at every parameter and radius. -/
theorem centerResidual_eq_cubicWeight_smul_kernelFilledQuotient_of_scaleZero
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ r,
      physicalCenterResidual θ r =
        physicalCenterCubicWeight θ r •
          centerResidualKernelFilledQuotient K θ r := by
  intro θ r
  have hzero :=
    centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_of_scaleZero hscale θ r
  by_cases hweight : physicalCenterCubicWeight θ r = 0
  · have hres : physicalCenterResidual θ r = 0 := by
      simpa only [hweight, zero_smul] using hzero
    simp only [centerResidualKernelFilledQuotient, hweight, ite_eq_left,
      hres, zero_smul]
  · simpa only [centerResidualKernelFilledQuotient, hweight, ite_false] using hzero

/-- Global zero-scale vanishing expresses the full displacement minus quadratic drift as
the cubic weight times the kernel-filled quotient. -/
theorem centerResidual_source_factorization_of_scaleZero
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ) =
        physicalCenterCubicWeight θ r •
          centerResidualKernelFilledQuotient K θ r := by
  intro θ r
  simpa only [physicalCenterResidual] using
    centerResidual_eq_cubicWeight_smul_kernelFilledQuotient_of_scaleZero K hscale θ r

/-- If the physical residual vanishes at zero control scale, the full displacement equals
the quadratic drift there. -/
theorem centerResidual_source_scale_zero_of_scaleZero
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ r, θ.1 = 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ) = 0 := by
  intro θ r hθ
  simpa only [physicalCenterResidual] using hscale θ r hθ

/-- Global zero-scale vanishing gives the filled-quotient factorization of the full
displacement minus quadratic drift at nonzero control scale and radius. -/
theorem centerResidual_source_punctured_factorization_of_scaleZero
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ) =
        (θ.1 * r ^ (3 : ℕ)) •
          centerResidualKernelFilledQuotient K θ r := by
  intro θ r hθ hr
  simpa only [physicalCenterCubicWeight] using
    centerResidual_source_factorization_of_scaleZero K hscale θ r

/-- Zero-scale vanishing on an open parameter-radius tube gives the zero-filled cubic
factorization throughout that tube. -/
theorem centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_on_radius
    (S : Set (ℝ × ℝ × ℝ)) (radius : ℝ)
    (hscale : ∀ θ ∈ S, ∀ r : ℝ, |r| < radius →
      θ.1 = 0 → physicalCenterResidual θ r = 0) :
    ∀ θ ∈ S, ∀ r : ℝ, |r| < radius →
      physicalCenterResidual θ r =
        physicalCenterCubicWeight θ r •
          centerBracketZeroFilledQuotient physicalCenterResidual θ r := by
  intro θ hθS r hradius
  by_cases hweight : physicalCenterCubicWeight θ r = 0
  · have hweight' : θ.1 * r ^ (3 : ℕ) = 0 := by
      simpa only [physicalCenterCubicWeight] using hweight
    have hres : physicalCenterResidual θ r = 0 := by
      rcases mul_eq_zero.mp hweight' with hθ | hrpow
      · exact hscale θ hθS r hradius hθ
      · have hr : r = 0 := by
          exact eq_zero_of_pow_eq_zero hrpow
        rw [hr]
        simpa only [physicalCenterResidual] using centerResidual_zeroRadius θ
    have hquot_zero :
        centerBracketZeroFilledQuotient physicalCenterResidual θ r = 0 := by
      simp only [centerBracketZeroFilledQuotient, hweight', ite_eq_left]
    rw [hres, hquot_zero]
    simp [hweight]
  · have hweight' : θ.1 * r ^ (3 : ℕ) ≠ 0 := by
      intro hzero
      apply hweight
      simpa only [physicalCenterCubicWeight] using hzero
    have hquot :
        centerBracketZeroFilledQuotient physicalCenterResidual θ r =
          physicalCenterResidual θ r / (θ.1 * r ^ (3 : ℕ)) := by
      simp only [centerBracketZeroFilledQuotient, hweight', ite_false]
    rw [hquot, smul_eq_mul]
    exact (mul_div_cancel₀ (physicalCenterResidual θ r) hweight').symm

end DFP.TwoLeg.Mixed
