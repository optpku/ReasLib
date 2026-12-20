/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/CenterResidualKernelFromBracket.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterResidualKernel
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.SignedFrameCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterDrift
import Mathlib.Tactic.FieldSimp
import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawFrameSlope

/-!
# Signed-frame data for the cubic center kernel

`FrameKernelDataOn` packages the first-frame orthogonality, signed raw frame and
displacement identities, and the quadratic remainder of a normalized bracket.
For the canonical bracket, the frame sign cancels against the sign of the second
displacement. Subtracting the quadratic drift then leaves the kernel multiplied
by `b * r ^ 3`.

The cover lemmas account for zero control and zero radius. With a kernel continuous
on a closed parameter tube, the same data give a source certificate and a uniform
bound for the physical residual.
-/

public section

noncomputable section

namespace DFP.TwoLeg.Mixed

/-- An orthogonal canonical frame with the signed second-displacement law and prescribed
first displacement gives a raw bracket witness carrying the canonical quadratic remainder. -/
theorem CenterRaw.bracketKernelCertificate_of_signedFrameData
    {θ : ℝ × ℝ × ℝ} {r K : ℝ}
    (horth :
      canonicalFirstFrame θ r * (canonicalFirstFrame θ r).transpose = 1)
    (hbranch :
      (CenterRaw.firstFrame θ.1 (input θ r) = canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • canonicalSecondNormalizedDisplacement θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • (-canonicalSecondNormalizedDisplacement θ r)))
    (hfirst :
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 =
        r • canonicalFirstNormalizedDisplacement θ r)
    (hkernel :
      canonicalCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 - centerBracketCoefficient θ * r = r ^ 2 * K := by
  have hbracket :
      (weightedCenterBracket (canonicalFirstFrame θ r)
        (canonicalFirstNormalizedDisplacement θ r)
        (canonicalSecondNormalizedDisplacement θ r)) 0 =
        canonicalCenterBracket θ r := by
    rfl
  obtain ⟨certificate, hcertificate⟩ :=
    CenterRaw.bracketCertificate_of_signedFrameData
      (F := canonicalFirstFrame θ r)
      (u₀ := canonicalFirstNormalizedDisplacement θ r)
      (u₁ := canonicalSecondNormalizedDisplacement θ r)
      (W := canonicalCenterBracket θ r)
      horth hbranch hfirst hbracket
  refine ⟨certificate, ?_⟩
  rw [hcertificate]
  exact hkernel

/-- Under the canonical signed-frame laws, a quadratic bracket remainder gives the
denominator-cleared cubic kernel identity for the physical center residual. -/
theorem centerResidual_eq_cubicKernel_of_signedFrameData
    {θ : ℝ × ℝ × ℝ} {r K : ℝ}
    (horth :
      canonicalFirstFrame θ r * (canonicalFirstFrame θ r).transpose = 1)
    (hbranch :
      (CenterRaw.firstFrame θ.1 (input θ r) = canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • canonicalSecondNormalizedDisplacement θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • (-canonicalSecondNormalizedDisplacement θ r)))
    (hfirst :
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 =
        r • canonicalFirstNormalizedDisplacement θ r)
    (hkernel :
      canonicalCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K) :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K := by
  obtain ⟨certificate, hbracket⟩ :=
    CenterRaw.bracketKernelCertificate_of_signedFrameData
      horth hbranch hfirst hkernel
  exact certificate.centerResidual_eq_cubicKernel hbracket

/-- Under the canonical signed-frame laws, coordinate-zero displacement is the
canonical weighted bracket times the control scale and radius. -/
theorem CenterRaw.fullCenterDisplacement_coord_zero_eq_canonicalBracket_of_signedFrameData
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (horth :
      canonicalFirstFrame θ r * (canonicalFirstFrame θ r).transpose = 1)
    (hbranch :
      (CenterRaw.firstFrame θ.1 (input θ r) = canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • canonicalSecondNormalizedDisplacement θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • (-canonicalSecondNormalizedDisplacement θ r)))
    (hfirst :
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 =
        r • canonicalFirstNormalizedDisplacement θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * canonicalCenterBracket θ r := by
  have hbracket :
      (weightedCenterBracket (canonicalFirstFrame θ r)
        (canonicalFirstNormalizedDisplacement θ r)
        (canonicalSecondNormalizedDisplacement θ r)) 0 =
        canonicalCenterBracket θ r := by
    rfl
  obtain ⟨certificate, hcertificate⟩ :=
    CenterRaw.bracketCertificate_of_signedFrameData
      (F := canonicalFirstFrame θ r)
      (u₀ := canonicalFirstNormalizedDisplacement θ r)
      (u₁ := canonicalSecondNormalizedDisplacement θ r)
      (W := canonicalCenterBracket θ r)
      horth hbranch hfirst hbracket
  have hraw := certificate.fullCenterDisplacement_coord_zero_eq_mul_bracket
  rw [hcertificate] at hraw
  exact hraw

/-- A frame path, two normalized displacement paths, and a scalar bracket path
indexed by the mixed parameter and radius. -/
structure FrameKernelSpec : Type where
  frame : (ℝ × ℝ × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  first : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ
  second : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ
  bracket : (ℝ × ℝ × ℝ) → ℝ → ℝ

/-- On `D`, the frame specification satisfies orthogonality, the signed second-step
and prescribed first-step displacement laws, the weighted bracket identity, and the
quadratic bracket remainder with kernel `K`. -/
structure FrameKernelDataOn
    (spec : FrameKernelSpec)
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (D : (ℝ × ℝ × ℝ) → ℝ → Prop) : Prop where
  orthogonal : ∀ θ r, D θ r →
    spec.frame θ r * (spec.frame θ r).transpose = 1
  branch : ∀ θ r, D θ r →
    (CenterRaw.firstFrame θ.1 (input θ r) = spec.frame θ r ∧
      (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
        r • spec.second θ r) ∨
    (CenterRaw.firstFrame θ.1 (input θ r) = -spec.frame θ r ∧
      (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
        r • (-spec.second θ r))
  firstDisplacement : ∀ θ r, D θ r →
    (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • spec.first θ r
  bracketValue : ∀ θ r, D θ r →
    (weightedCenterBracket (spec.frame θ r) (spec.first θ r) (spec.second θ r)) 0 =
      spec.bracket θ r
  bracketKernel : ∀ θ r, D θ r →
    spec.bracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r

/-- The specification formed by the canonical first frame, the two canonical
normalized displacements, and the canonical center bracket. -/
@[expose]
def canonicalFrameKernelSpec : FrameKernelSpec :=
  { frame := canonicalFirstFrame
    first := canonicalFirstNormalizedDisplacement
    second := canonicalSecondNormalizedDisplacement
    bracket := canonicalCenterBracket }

/-- The canonical frame laws and quadratic bracket remainder on an arbitrary predicate `D`. -/
abbrev CanonicalFrameKernelDataOn
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (D : (ℝ × ℝ × ℝ) → ℝ → Prop) : Prop :=
  FrameKernelDataOn canonicalFrameKernelSpec K D

/-- The canonical frame laws and quadratic bracket remainder at nonzero scale and radius. -/
abbrev CanonicalFrameKernelData (K : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    Prop :=
  CanonicalFrameKernelDataOn K (fun θ r ↦ θ.1 ≠ 0 ∧ r ≠ 0)

/-- Frame data on `D` give a raw bracket witness at each point of `D` with the
bracket value prescribed by the specification. -/
theorem FrameKernelDataOn.bracketCertificate
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hD : D θ r) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 = spec.bracket θ r := by
  have hbracket := data.bracketValue θ r hD
  exact CenterRaw.bracketCertificate_of_signedFrameData
    (F := spec.frame θ r) (u₀ := spec.first θ r) (u₁ := spec.second θ r)
    (W := spec.bracket θ r) (data.orthogonal θ r hD)
    (data.branch θ r hD) (data.firstDisplacement θ r hD) hbracket

/-- An order-two bracket germ with zero constant term and the prescribed linear term
gives a uniform local bound on the zero-filled cubic quotient over a compact set
when the radius tube is covered by the frame domain and explicit radius-zero witnesses. -/
theorem FrameKernelDataOn.zeroFilledQuotient_uniformBound_of_localCover
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (S : Set (ℝ × ℝ × ℝ))
    (hS : IsCompact S)
    (hW : IndependentRadiusTruncatedGerm
      (fun θ r ↦ spec.bracket θ r) S 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hcover : ∀ θ ∈ S, ∀ r : ℝ, |r| < δ₀ → r = 0 ∨ D θ r)
    (hzero : ∀ θ ∈ S,
      ∃ certificate : CenterRaw.BracketCertificate θ.1 0 (input θ 0),
        certificate.bracket 0 = spec.bracket θ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ S, ∀ r : ℝ, |r| < δ →
      ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤ C := by
  have hcertificate : ∀ θ ∈ S, ∀ r : ℝ, |r| < δ₀ →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 = spec.bracket θ r := by
    intro θ hθ r hr
    rcases hcover θ hθ r hr with hrzero | hD
    · subst r
      exact hzero θ hθ
    · exact data.bracketCertificate hD
  exact centerResidual_zeroFilledQuotient_uniformBound_of_bracketGerm
    (W := fun θ r ↦ spec.bracket θ r) hS hW δ₀ hδ₀ hcertificate

/-- A local frame-domain cover with radius-zero witnesses and the prescribed bracket
germ on the compact parameter set yields a uniform cubic residual estimate under
global scale-zero vanishing. -/
theorem FrameKernelDataOn.uniformBound_of_localCover
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (S : Set (ℝ × ℝ × ℝ))
    (hS : IsCompact S)
    (hW : IndependentRadiusTruncatedGerm
      (fun θ r ↦ spec.bracket θ r) S 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ ∈ S, ∀ r : ℝ, |r| < δ₀ → r = 0 ∨ D θ r)
    (hzero : ∀ θ ∈ S,
      ∃ certificate : CenterRaw.BracketCertificate θ.1 0 (input θ 0),
        certificate.bracket 0 = spec.bracket θ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ S, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  have hquotient := data.zeroFilledQuotient_uniformBound_of_localCover
    S hS hW δ₀ hδ₀ hcover hzero
  have hfactor :=
    centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_of_scaleZero hscale
  have hfactor' : ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ) =
        (θ.1 * r ^ (3 : ℕ)) •
          centerBracketZeroFilledQuotient physicalCenterResidual θ r := by
    intro θ r
    simpa only [physicalCenterResidual, physicalCenterCubicWeight] using hfactor θ r
  exact centerResidual_uniformBound_of_cubicFactorization hfactor' hquotient

/-- A local frame-domain cover with radius-zero witnesses and the prescribed bracket
germ on the compact parameter set yields a uniform cubic residual estimate when
the residual vanishes at zero scale on that set. -/
theorem FrameKernelDataOn.uniformBound_of_localCover_on
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (S : Set (ℝ × ℝ × ℝ))
    (hS : IsCompact S)
    (hW : IndependentRadiusTruncatedGerm
      (fun θ r ↦ spec.bracket θ r) S 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hscale : ∀ θ ∈ S, ∀ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ ∈ S, ∀ r : ℝ, |r| < δ₀ → r = 0 ∨ D θ r)
    (hzero : ∀ θ ∈ S,
      ∃ certificate : CenterRaw.BracketCertificate θ.1 0 (input θ 0),
        certificate.bracket 0 = spec.bracket θ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ S, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  have hquotient := data.zeroFilledQuotient_uniformBound_of_localCover
    S hS hW δ₀ hδ₀ hcover hzero
  obtain ⟨C, hC, δ, hδ, hQ⟩ := hquotient
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro θ hθ r hr
  have hfactor := centerResidual_eq_cubicWeight_smul_zeroFilledQuotient_on
    S hscale θ hθ r
  have hfactor' :
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ (2 : ℕ) =
      (θ.1 * r ^ (3 : ℕ)) •
        centerBracketZeroFilledQuotient physicalCenterResidual θ r := by
    simpa only [physicalCenterResidual, physicalCenterCubicWeight] using hfactor
  rw [hfactor']
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  have hnonneg : 0 ≤ |θ.1| * |r| ^ (3 : ℕ) := by positivity
  calc
    (|θ.1| * |r| ^ (3 : ℕ)) *
        ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤
        (|θ.1| * |r| ^ (3 : ℕ)) * C :=
      mul_le_mul_of_nonneg_left (hQ θ hθ r hr) hnonneg
    _ = C * |θ.1| * |r| ^ (3 : ℕ) := by ring
    _ = C * |θ.1| * |r| ^ (3 : ℝ) := by
      have hpow : |r| ^ (3 : ℝ) = |r| ^ (3 : ℕ) := by
        norm_num [Real.rpow_natCast]
      rw [hpow]

/-- On the frame domain, coordinate-zero displacement equals the specified bracket
times the control scale and radius. -/
theorem FrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_specBracket
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hD : D θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * spec.bracket θ r := by
  obtain ⟨certificate, hbracket⟩ := data.bracketCertificate hD
  have hraw := certificate.fullCenterDisplacement_coord_zero_eq_mul_bracket
  rw [hbracket] at hraw
  exact hraw

/-- If a region is covered by the frame domain and the zero scale and radius branches,
and the residual vanishes at zero scale there, coordinate-zero displacement equals
the specified bracket times the control scale and radius throughout the region. -/
theorem FrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_specBracket_of_cover
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * spec.bracket θ r := by
  rcases hcover θ r hP with hθ | hr | hD
  · have hres := hscale θ r hP hθ
    have hcoefficient : centerDriftCoefficient θ = 0 := by
      rw [centerDriftCoefficient_eq_control_mul_centerBracketCoefficient]
      simp [hθ]
    have heval :
        (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 = 0 := by
      simpa only [physicalCenterResidual, hcoefficient, zero_mul, sub_zero] using hres
    rw [heval, hθ]
    simp
  · have hres : physicalCenterResidual θ 0 = 0 := by
      simpa only [physicalCenterResidual] using centerResidual_zeroRadius θ
    have heval :
        (observableMap θ.1 (input θ 0)).fullCenterDisplacement 0 = 0 := by
      simpa [physicalCenterResidual] using hres
    rw [hr, heval]
    simp
  · exact data.fullCenterDisplacement_coord_zero_eq_specBracket hD

/-- On the frame domain, the physical center residual equals the control scale times
the radius times the specified bracket after subtracting its linear term. -/
theorem FrameKernelDataOn.centerResidual_eq_controlRadius_mul_specBracketResidual
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hD : D θ r) :
    physicalCenterResidual θ r =
      (θ.1 * r) * (spec.bracket θ r - centerBracketCoefficient θ * r) := by
  have hraw := data.fullCenterDisplacement_coord_zero_eq_specBracket hD
  unfold physicalCenterResidual
  rw [hraw, centerDriftCoefficient_eq_control_mul_centerBracketCoefficient]
  ring

/-- Canonical frame data give a raw witness for the canonical bracket value
at nonzero control scale and radius. -/
theorem CanonicalFrameKernelData.bracketCertificate
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 = canonicalCenterBracket θ r := by
  have hD : θ.1 ≠ 0 ∧ r ≠ 0 := ⟨hθ, hr⟩
  exact FrameKernelDataOn.bracketCertificate data hD

/-- At nonzero scale and radius, canonical frame data express coordinate-zero
displacement as the canonical bracket times the control scale and radius. -/
theorem CanonicalFrameKernelData.fullCenterDisplacement_coord_zero_eq_canonicalBracket
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * canonicalCenterBracket θ r := by
  exact FrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_specBracket data ⟨hθ, hr⟩

/-- At each point of the frame domain, a raw bracket witness satisfies the
specified quadratic remainder after subtraction of the linear term. -/
theorem FrameKernelDataOn.bracketKernelCertificate
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hD : D θ r) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 - centerBracketCoefficient θ * r = r ^ 2 * K θ r := by
  obtain ⟨certificate, hbracket⟩ := data.bracketCertificate hD
  refine ⟨certificate, ?_⟩
  rw [hbracket]
  exact data.bracketKernel θ r hD

/-- At nonzero scale and radius, canonical frame data give a raw bracket witness
satisfying the quadratic remainder with kernel `K`. -/
theorem CanonicalFrameKernelData.bracketKernelCertificate
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 - centerBracketCoefficient θ * r = r ^ 2 * K θ r := by
  exact FrameKernelDataOn.bracketKernelCertificate data ⟨hθ, hr⟩

/-- Frame data covering every nonzero scale and radius give a center residual kernel
certificate when scale-zero vanishing and kernel continuity on the prescribed
closed parameter tube are supplied. -/
@[expose]
def FrameKernelDataOn.toKernelCertificate
    {β B : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualKernelCertificate β B :=
  CenterResidualKernelCertificate.of_rawBracketKernel K radius hradius hscale
    (fun θ r hθ hr ↦ data.bracketKernelCertificate (hcover θ r hθ hr)) hK

/-- A frame domain covering every nonzero scale and radius, global scale-zero vanishing,
and kernel continuity on the prescribed closed tube imply a uniform local cubic
residual estimate on the parameter set. -/
theorem FrameKernelDataOn.uniformBound_of_globalCover
    {β B : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  exact (data.toKernelCertificate radius hradius hscale hcover hK).uniformBound

/-- On the frame domain, the physical center residual is the cubic weight times the kernel. -/
theorem FrameKernelDataOn.centerResidual_eq_cubicKernel
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hD : D θ r) :
    physicalCenterResidual θ r = (θ.1 * r ^ 3) • K θ r := by
  obtain ⟨certificate, hkernel⟩ := data.bracketKernelCertificate hD
  exact certificate.centerResidual_eq_cubicKernel hkernel

/-- At nonzero control scale and radius, canonical frame data give the cubic kernel
identity for the physical center residual. -/
theorem CanonicalFrameKernelData.centerResidual_eq_cubicKernel
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    physicalCenterResidual θ r = (θ.1 * r ^ 3) • K θ r := by
  exact FrameKernelDataOn.centerResidual_eq_cubicKernel data ⟨hθ, hr⟩

/-- A frame domain covering the nonzero-scale, nonzero-radius part of a region gives
the cubic kernel identity throughout that region if the residual vanishes at zero scale there. -/
theorem FrameKernelDataOn.centerResidual_eq_cubicKernel_of_cover
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K θ r := by
  have hcover' : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨
        ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
          certificate.bracket 0 = spec.bracket θ r := by
    intro θ r hP'
    rcases hcover θ r hP' with hθ | hr | hD
    · exact Or.inl hθ
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (data.bracketCertificate hD))
  have hkernel' : ∀ θ r, P θ r → θ.1 ≠ 0 → r ≠ 0 →
      spec.bracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r := by
    intro θ r hP' hθ hr
    rcases hcover θ r hP' with hθzero | hrzero | hD
    · exact (hθ hθzero).elim
    · exact (hr hrzero).elim
    · exact data.bracketKernel θ r hD
  exact centerResidual_eq_cubicKernel_of_bracketCertificateCover
    (K := K) (W := fun θ r ↦ spec.bracket θ r) (P := P)
    hscale hcover' hkernel' hP

/-- With frame coverage off the zero-scale and zero-radius branches and scale-zero
vanishing on the region, coordinate-zero displacement is quadratic drift plus the
weighted cubic kernel throughout the region. -/
theorem FrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_drift_add_cubicKernel_of_cover
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      centerDriftCoefficient θ * r ^ 2 +
        physicalCenterCubicWeight θ r • K θ r := by
  have hres := data.centerResidual_eq_cubicKernel_of_cover hscale hcover hP
  unfold physicalCenterResidual at hres
  linarith

/-- Canonical frame data on the punctured chart and global scale-zero vanishing give
the physical cubic kernel identity at every control scale and radius. -/
theorem CanonicalFrameKernelData.centerResidual_eq_cubicKernel_of_removableBranches
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K θ r := by
  apply FrameKernelDataOn.centerResidual_eq_cubicKernel_of_cover
    (P := fun _ _ ↦ True) data
  · intro θ r _ hθ
    exact hscale θ r hθ
  · intro θ r _
    by_cases hθ : θ.1 = 0
    · exact Or.inl hθ
    · by_cases hr : r = 0
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hθ, hr⟩)
  · trivial

/-- Construct a center residual kernel certificate from canonical punctured frame data,
global scale-zero vanishing, and kernel continuity on the closed parameter tube of
the prescribed positive radius. -/
@[expose]
def CenterResidualKernelCertificate.of_canonicalFrameData
    {β B : ℝ}
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (data : CanonicalFrameKernelData K)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualKernelCertificate β B :=
  FrameKernelDataOn.toKernelCertificate data radius hradius hscale
    (fun _θ _r hθ hr ↦ ⟨hθ, hr⟩) hK

/-- Construct a center residual kernel certificate from canonical punctured frame data
and tube continuity when the zero-scale displacement vanishes at the reduced base
shape `(r, 2, 1)` for every radius. -/
@[expose]
def CanonicalFrameKernelData.toKernelCertificate
    {β B : ℝ} {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hbase : ∀ r : ℝ,
      (observableMap 0 (r, 2, 1)).fullCenterDisplacement 0 = 0)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualKernelCertificate β B :=
  CenterResidualKernelCertificate.of_canonicalFrameData K radius hradius
    (fun θ r hθ ↦ centerResidual_zeroScale_of_baseShapeCertificate θ r hθ (hbase r))
    data hK

open scoped EuclideanSpace Matrix

/-- An orthogonal canonical first frame with signed displacement data gives the first
coordinate of the full displacement as the control-radius factor times the mixed bracket. -/
theorem CenterRaw.fullCenterDisplacement_zero_eq_bracket_of_signedFrame
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (horth :
      canonicalFirstFrame θ r * (canonicalFirstFrame θ r).transpose = 1)
    (hbranch :
      (CenterRaw.firstFrame θ.1 (input θ r) = canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • canonicalSecondNormalizedDisplacement θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -canonicalFirstFrame θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • (-canonicalSecondNormalizedDisplacement θ r)))
    (hfirst :
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 =
        r • canonicalFirstNormalizedDisplacement θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * mixedCenterBracket θ r := by
  have hcanonical :=
    CenterRaw.fullCenterDisplacement_coord_zero_eq_canonicalBracket_of_signedFrameData
      horth hbranch hfirst
  rw [mixedCenterBracket_eq_canonicalCenterBracket]
  exact hcanonical

/-- Pointwise canonical frame data record orthogonality, the simultaneous sign choice for
the first frame and second displacement, and the first displacement formula. -/
structure CanonicalCenterFrameData
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : Prop where
  orthogonal :
    canonicalFirstFrame θ r * (canonicalFirstFrame θ r).transpose = 1
  branch :
    (CenterRaw.firstFrame θ.1 (input θ r) = canonicalFirstFrame θ r ∧
      (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
        r • canonicalSecondNormalizedDisplacement θ r) ∨
    (CenterRaw.firstFrame θ.1 (input θ r) = -canonicalFirstFrame θ r ∧
      (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
        r • (-canonicalSecondNormalizedDisplacement θ r))
  firstDisplacement :
    (CenterRaw.firstStep θ.1 (input θ r)).2.2 =
      r • canonicalFirstNormalizedDisplacement θ r

/-- Canonical frame-kernel data give pointwise canonical frame data at each point of their
domain. -/
@[expose]
def CanonicalCenterFrameData.ofFrameKernelData
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn canonicalFrameKernelSpec K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hD : D θ r) :
    CanonicalCenterFrameData θ r := by
  exact
    { orthogonal := data.orthogonal θ r hD
      branch := data.branch θ r hD
      firstDisplacement := data.firstDisplacement θ r hD }

/-- A canonical center-frame certificate produces the
raw bracket certificate whose scalar coordinate is `mixedCenterBracket`. -/
theorem CanonicalCenterFrameData.bracketCertificate
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (data : CanonicalCenterFrameData θ r) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 = mixedCenterBracket θ r := by
  have hbracket :
      (weightedCenterBracket (canonicalFirstFrame θ r)
        (canonicalFirstNormalizedDisplacement θ r)
        (canonicalSecondNormalizedDisplacement θ r)) 0 =
        canonicalCenterBracket θ r := by
    rfl
  obtain ⟨certificate, hcertificate⟩ :=
    CenterRaw.bracketCertificate_of_signedFrameData
      (F := canonicalFirstFrame θ r)
      (u₀ := canonicalFirstNormalizedDisplacement θ r)
      (u₁ := canonicalSecondNormalizedDisplacement θ r)
      (W := canonicalCenterBracket θ r)
      data.orthogonal data.branch data.firstDisplacement hbracket
  refine ⟨certificate, ?_⟩
  rw [hcertificate, mixedCenterBracket_eq_canonicalCenterBracket]

/-- The packaged frame certificate gives the raw
coordinate-zero full-center displacement in mixed-bracket form. -/
theorem CanonicalCenterFrameData.fullCenterDisplacement_coord_zero
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (data : CanonicalCenterFrameData θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * mixedCenterBracket θ r := by
  exact CenterRaw.fullCenterDisplacement_zero_eq_bracket_of_signedFrame
    data.orthogonal data.branch data.firstDisplacement

/-- The packaged frame certificate gives the physical
center residual as the mixed bracket residual. -/
theorem CanonicalCenterFrameData.centerResidual
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (data : CanonicalCenterFrameData θ r) :
    physicalCenterResidual θ r =
      (θ.1 * r) * (mixedCenterBracket θ r - centerBracketCoefficient θ * r) := by
  exact centerResidual_eq_scaledBracket_of_signedFrame
    data.orthogonal data.branch data.firstDisplacement

/-- A packaged frame certificate and a quadratic
bracket remainder produce the denominator-cleared cubic residual identity. -/
theorem CanonicalCenterFrameData.centerResidual_eq_cubicKernel
    {θ : ℝ × ℝ × ℝ} {r K : ℝ}
    (data : CanonicalCenterFrameData θ r)
    (hkernel : mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K) :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K := by
  have hres := data.centerResidual
  rw [hres, hkernel]
  simp only [physicalCenterCubicWeight, smul_eq_mul]
  ring

/-- Punctured canonical frame data expose the raw
coordinate-zero displacement as the control-radius factor times the mixed bracket. -/
theorem CanonicalFrameKernelData.fullCenterDisplacement_coord_zero_eq_mixedCenterBracket
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (data : CanonicalFrameKernelData K)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * mixedCenterBracket θ r := by
  have hcanonical :=
    data.fullCenterDisplacement_coord_zero_eq_canonicalBracket hθ hr
  rw [mixedCenterBracket_eq_canonicalCenterBracket]
  exact hcanonical

/-- A domain-indexed canonical frame cover extends the
raw mixed-bracket displacement identity across the zero-scale and zero-radius branches. -/
theorem CanonicalFrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_mixedCenterBracket_of_cover
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      (θ.1 * r) * mixedCenterBracket θ r := by
  have hcanonical :=
    FrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_specBracket_of_cover
      data hscale hcover hP
  rw [mixedCenterBracket_eq_canonicalCenterBracket]
  simpa only [canonicalFrameKernelSpec] using hcanonical

/-- A covered canonical frame transports the physical
center residual to the mixed bracket remainder without dividing by either
the scale or the radius. -/
theorem CanonicalFrameKernelDataOn.centerResidual_eq_controlRadius_mul_mixedCenterBracketResidual_of_cover
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    physicalCenterResidual θ r =
      (θ.1 * r) * (mixedCenterBracket θ r - centerBracketCoefficient θ * r) := by
  have hraw :=
    data.fullCenterDisplacement_coord_zero_eq_mixedCenterBracket_of_cover
      hscale hcover hP
  unfold physicalCenterResidual
  rw [hraw, centerDriftCoefficient_eq_control_mul_centerBracketCoefficient]
  ring

/-- A frame-kernel certificate gives the punctured
center residual in mixed-bracket cubic-kernel form without a global cover. -/
theorem CanonicalFrameKernelDataOn.centerResidual_eq_mixedBracketCubicKernel
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hkernel : D θ r →
      mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    (hD : D θ r) :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K θ r := by
  have hkernel' :
      canonicalCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r := by
    rw [← mixedCenterBracket_eq_canonicalCenterBracket]
    exact hkernel hD
  have hres :=
    FrameKernelDataOn.centerResidual_eq_controlRadius_mul_specBracketResidual
      (spec := canonicalFrameKernelSpec) data hD
  rw [hres]
  simp only [canonicalFrameKernelSpec]
  rw [hkernel']
  simp only [physicalCenterCubicWeight, smul_eq_mul]
  ring

/-- The pointwise raw evaluator is the quadratic drift
plus a mixed-bracket cubic kernel on a certified punctured frame chart. -/
theorem CanonicalFrameKernelDataOn.fullCenterDisplacement_coord_zero_eq_drift_add_mixedBracketCubicKernel
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hkernel : D θ r →
      mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    (hD : D θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      centerDriftCoefficient θ * r ^ 2 +
        physicalCenterCubicWeight θ r • K θ r := by
  have hres := data.centerResidual_eq_mixedBracketCubicKernel hkernel hD
  unfold physicalCenterResidual at hres
  linarith

/-- The punctured zero-filled quotient is exactly the
mixed-bracket kernel, with no assumptions on removable branches. -/
theorem CanonicalFrameKernelDataOn.centerResidual_zeroFilledQuotient_eq_kernel
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hkernel : D θ r →
      mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    (hD : D θ r)
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    centerBracketZeroFilledQuotient physicalCenterResidual θ r = K θ r := by
  have hres := data.centerResidual_eq_mixedBracketCubicKernel hkernel hD
  have hweight : θ.1 * r ^ (3 : ℕ) ≠ 0 :=
    mul_ne_zero hθ (pow_ne_zero 3 hr)
  simp only [centerBracketZeroFilledQuotient, hweight, ite_false,
    physicalCenterCubicWeight, hres, smul_eq_mul]
  field_simp [hweight]

/-- A covered canonical frame and a mixed-bracket quadratic
remainder assemble the full denominator-cleared cubic center residual. -/
theorem CanonicalFrameKernelDataOn.centerResidual_eq_mixedBracketCubicKernel_of_cover
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    (hkernel : ∀ θ r, P θ r →
      D θ r →
        mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    physicalCenterResidual θ r = physicalCenterCubicWeight θ r • K θ r := by
  rcases hcover θ r hP with hθ | hr | hD
  · have hres := hscale θ r hP hθ
    rw [hres, physicalCenterCubicWeight, hθ]
    simp
  · subst r
    have hres : physicalCenterResidual θ 0 = 0 := by
      simpa only [physicalCenterResidual] using centerResidual_zeroRadius θ
    rw [hres, physicalCenterCubicWeight]
    simp
  · exact data.centerResidual_eq_mixedBracketCubicKernel
      (hkernel θ r hP) hD

/-- The covered raw evaluator is the quadratic drift plus
the mixed-bracket cubic kernel, including both removable branches. -/
theorem CanonicalFrameKernelDataOn.fullCenterDisplacement_zero_eq_drift_add_cubic_of_cover
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (hscale : ∀ θ r, P θ r → θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    (hkernel : ∀ θ r, P θ r →
      D θ r →
        mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 =
      centerDriftCoefficient θ * r ^ 2 +
        physicalCenterCubicWeight θ r • K θ r := by
  have hres := data.centerResidual_eq_mixedBracketCubicKernel_of_cover
    hscale hcover hkernel hP
  unfold physicalCenterResidual at hres
  linarith

/-- On the punctured covered branch, the parent
zero-filled residual quotient is exactly the supplied mixed-bracket kernel. -/
theorem CanonicalFrameKernelDataOn.centerResidual_zeroFilledQuotient_eq_kernel_of_cover
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D P : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (hcover : ∀ θ r, P θ r →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    (hkernel : ∀ θ r, P θ r →
      D θ r →
        mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hP : P θ r)
    (hθ : θ.1 ≠ 0) (hr : r ≠ 0) :
    centerBracketZeroFilledQuotient physicalCenterResidual θ r = K θ r := by
  have hD : D θ r := by
    rcases hcover θ r hP with hθzero | hrzero | hD
    · exact (hθ hθzero).elim
    · exact (hr hrzero).elim
    · exact hD
  exact data.centerResidual_zeroFilledQuotient_eq_kernel
    (hkernel θ r hP) hD hθ hr

/-- A local punctured frame cover identifies the filled residual quotient with the stored
kernel throughout the open parameter-radius tube. -/
theorem FrameKernelDataOn.localFilledQuotient_eq_kernel
    {β B radius : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 ≠ 0 → r ≠ 0 → D θ r)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B)
    {r : ℝ} (hr : |r| < radius) :
    centerResidualKernelFilledQuotient K θ r = K θ r := by
  by_cases hweight : physicalCenterCubicWeight θ r = 0
  · simp only [centerResidualKernelFilledQuotient, hweight, ite_eq_left]
  · have hθne : θ.1 ≠ 0 := by
      intro hθzero
      apply hweight
      simp only [physicalCenterCubicWeight, hθzero, zero_mul]
    have hrne : r ≠ 0 := by
      intro hrzero
      apply hweight
      simp [physicalCenterCubicWeight, hrzero]
    have hD : D θ r := hcover θ hθ r hr hθne hrne
    have hres := data.centerResidual_eq_cubicKernel hD
    have hweight' : θ.1 * r ^ (3 : ℕ) ≠ 0 := by
      simpa only [physicalCenterCubicWeight] using hweight
    have hquot :
        centerBracketZeroFilledQuotient physicalCenterResidual θ r = K θ r := by
      simp only [centerBracketZeroFilledQuotient, hweight', ite_false, hres,
        smul_eq_mul]
      field_simp [hweight']
    simp only [centerResidualKernelFilledQuotient, hweight, ite_false]
    exact hquot

/-- A removable-branch cover specializes to the punctured
cover required by the denominator-cleared frame-kernel identity. -/
theorem FrameKernelDataOn.puncturedCover_of_removableCover
    {β B radius : ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 = 0 ∨ r = 0 ∨ D θ r) :
    ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 ≠ 0 → r ≠ 0 → D θ r := by
  intro θ hθ r hr hθne hrne
  rcases hcover θ hθ r hr with hθzero | hrzero | hD
  · exact (hθne hθzero).elim
  · exact (hrne hrzero).elim
  · exact hD

/-- A local punctured frame cover, zero-scale vanishing, and kernel continuity on the
closed tube give a filled-quotient certificate. -/
@[expose]
noncomputable def FrameKernelDataOn.toLocalSourceCertificate
    {β B radius : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualSourceCertificate β B
      (centerResidualKernelFilledQuotient K) :=
  { kernel := K
    radius := radius
    radius_pos := hradius
    scale_zero := centerResidual_source_scale_zero_of_scaleZero hscale
    punctured_factorization :=
      centerResidual_source_punctured_factorization_of_scaleZero K hscale
    kernel_continuous := hK
    quotient_eq_kernel :=
      fun _ hθ _ hr ↦ data.localFilledQuotient_eq_kernel hcover hθ hr }

/-- A local frame cover allowing the removable scale-zero and radius-zero branches gives a
filled-quotient certificate under zero-scale vanishing and kernel continuity. -/
@[expose]
noncomputable def FrameKernelDataOn.toLocalSourceCertificate_of_removableCover
    {β B radius : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualSourceCertificate β B
      (centerResidualKernelFilledQuotient K) :=
  data.toLocalSourceCertificate hradius hscale
    (FrameKernelDataOn.puncturedCover_of_removableCover hcover) hK

/-- A global punctured frame cover and zero-scale vanishing give a certificate for the
induced filled quotient when the kernel is continuous on the closed tube. -/
@[expose]
noncomputable def FrameKernelDataOn.toSourceCertificate
    {β B : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualSourceCertificate β B
      (kernelFilledCubicQuotient
        (data.toKernelCertificate radius hradius hscale hcover hK)) :=
  (data.toKernelCertificate radius hradius hscale hcover hK).toSourceCertificate

/-- A global punctured frame cover expresses the full displacement minus quadratic drift as
the cubic weight times the induced filled quotient on the punctured domain. -/
theorem FrameKernelDataOn.source_punctured_factorization
    {β B : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ) =
        (θ.1 * r ^ (3 : ℕ)) •
          kernelFilledCubicQuotient
            (data.toKernelCertificate radius hradius hscale hcover hK) θ r := by
  exact (data.toSourceCertificate radius hradius hscale hcover hK).punctured_factorization

/-- The filled quotient induced by a global punctured frame cover agrees with the stored
kernel on the open parameter-radius tube. -/
theorem FrameKernelDataOn.source_quotient_eq_kernel
    {β B : ℝ}
    {spec : FrameKernelSpec}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : FrameKernelDataOn spec K D)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < radius →
      kernelFilledCubicQuotient
          (data.toKernelCertificate radius hradius hscale hcover hK) θ r =
        K θ r := by
  exact (data.toSourceCertificate radius hradius hscale hcover hK).quotient_eq_kernel

/-- The filled residual quotient equals the canonical frame kernel on the open parameter-
radius tube covered away from zero scale and radius. -/
theorem CanonicalFrameKernelDataOn.kernelFilledQuotient_eq_kernel_of_localCover
    {β B : ℝ}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (radius : ℝ)
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 ≠ 0 → r ≠ 0 → D θ r)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B)
    {r : ℝ} (hr : |r| < radius) :
    centerResidualKernelFilledQuotient K θ r = K θ r :=
  FrameKernelDataOn.localFilledQuotient_eq_kernel (radius := radius) data hcover hθ hr

/-- Canonical frame data covering the punctured parameter-radius tube give a filled-
quotient certificate when the residual vanishes at zero scale and the kernel is continuous
on the closed tube. -/
@[expose]
noncomputable def CanonicalFrameKernelDataOn.toLocalSourceCertificate
    {β B : ℝ}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : CanonicalFrameKernelDataOn K D)
    (radius : ℝ)
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 ≠ 0 → r ≠ 0 → D θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualSourceCertificate β B
      (centerResidualKernelFilledQuotient K) :=
  FrameKernelDataOn.toLocalSourceCertificate (radius := radius) data hradius hscale hcover hK

/-- A punctured projection-domain point supplies
    the canonical frame/displacement certificate used by the center bracket. -/
theorem CanonicalCenterFrameData.of_projectionDomain
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hdomain : mixedRawProjectionDomain θ r) :
    CanonicalCenterFrameData θ r := by
  have hinput : input θ r = (r, 2 + θ.2.1 * θ.1 * r, 1 + θ.2.2 * θ.1 * r) :=
    input_apply θ.1 θ.2.1 θ.2.2 r
  have hfirst := rawFirstFrameData_of_projectionDomain θ r hdomain
  have horthRaw := mixedRawFirstFrame_mul_transpose_of_projectionDomain θ r hdomain
  have horthRaw' :
      mixedIndependentRawFirstFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) *
        (mixedIndependentRawFirstFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)).transpose = 1 := by
    simpa [mixedIndependentRawFirstFrame, CenterRaw.firstFrame,
      CenterRaw.firstStep, CenterRaw.initialMetric, CenterRaw.initialGradient,
      hinput] using horthRaw
  have horth : canonicalFirstFrame θ r * (canonicalFirstFrame θ r).transpose = 1 := by
    rcases hfirst.1 with hframe | hframe
    · rw [← hframe]
      exact horthRaw'
    · have hraw' :
          (-canonicalFirstFrame θ r) * (-canonicalFirstFrame θ r).transpose = 1 := by
        simpa [hframe] using horthRaw'
      simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hraw'
  have hsecond := mixedRawSecondDisplacement_eq_signedCanonical θ r hdomain
  have hfirstDisp :
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 =
        r • canonicalFirstNormalizedDisplacement θ r := by
    have hdenom : 0 < 1 + 2 * θ.1 * r + r ^ 2 :=
      mixedFirstDisplacement_denominator_pos hdomain
    rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
    have hden :
        (input θ r).2.2 ^ 2 * (input θ r).2.1 ^ 2 * r ^ 2 *
          (1 + 2 * θ.1 * r + r ^ 2) ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hh))
          (pow_ne_zero 2 (ne_of_gt hp))) (pow_ne_zero 2 hr))
        (ne_of_gt hdenom)
    simpa [canonicalFirstNormalizedDisplacement, hinput,
      CenterRaw.firstStep, CenterRaw.initialMetric, CenterRaw.initialGradient] using
      CenterRaw.firstStep_displacement_eq_radius_smul θ.1 r
        (input θ r).2.1 (input θ r).2.2 hden
  refine { orthogonal := horth, branch := ?_, firstDisplacement := hfirstDisp }
  simpa [canonicalFirstFrame, canonicalSecondNormalizedDisplacement,
    centerSecondDisplacementLow, centerSecondDisplacementHigh,
    centerSecondDisplacementGradientLow, centerSecondDisplacementGradientHigh,
    CenterRaw.secondNormalizedDisplacement] using hsecond

/-- A projection-domain family and a canonical
    bracket kernel identity assemble the reusable frame-kernel certificate. -/
theorem CanonicalFrameKernelDataOn.of_projectionDomain
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hD : ∀ θ r, D θ r → mixedRawProjectionDomain θ r)
    (hkernel : ∀ θ r, D θ r →
      canonicalCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r) :
    CanonicalFrameKernelDataOn K D := by
  refine
    { orthogonal := ?_
      branch := ?_
      firstDisplacement := ?_
      bracketValue := ?_
      bracketKernel := ?_ }
  · intro θ r hpoint
    exact (CanonicalCenterFrameData.of_projectionDomain
      (hD θ r hpoint)).orthogonal
  · intro θ r hpoint
    exact (CanonicalCenterFrameData.of_projectionDomain
      (hD θ r hpoint)).branch
  · intro θ r hpoint
    exact (CanonicalCenterFrameData.of_projectionDomain
      (hD θ r hpoint)).firstDisplacement
  · intro θ r hpoint
    rfl
  · intro θ r hpoint
    exact hkernel θ r hpoint

/-- The mixed-bracket kernel form is transported
    to the canonical frame-kernel package by the shared bracket identity. -/
theorem CanonicalFrameKernelDataOn.of_projectionDomain_of_mixedKernel
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hD : ∀ θ r, D θ r → mixedRawProjectionDomain θ r)
    (hkernel : ∀ θ r, D θ r →
      mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r) :
    CanonicalFrameKernelDataOn K D := by
  apply CanonicalFrameKernelDataOn.of_projectionDomain hD
  intro θ r hpoint
  rw [← mixedCenterBracket_eq_canonicalCenterBracket]
  exact hkernel θ r hpoint

/-- A quadratic mixed-bracket remainder with kernel `K` on a subdomain `D` of the raw
projection domain gives a center-residual certificate for the kernel-filled quotient.
The radius is positive, the residual vanishes at zero scale, and `D` covers the
open tube away from zero scale and zero radius. The kernel is jointly continuous
on the closed tube. -/
@[expose] noncomputable def CenterResidualSourceCertificate.ofProjectionDomain
    {β B radius : ℝ}
    {K : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hradius : 0 < radius)
    (hscale : ∀ θ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hD : ∀ θ r, D θ r → mixedRawProjectionDomain θ r)
    (hcover : ∀ θ, θ ∈ parameterSet β B → ∀ r : ℝ, |r| < radius →
      θ.1 = 0 ∨ r = 0 ∨ D θ r)
    (hkernel : ∀ θ r, D θ r →
      mixedCenterBracket θ r - centerBracketCoefficient θ * r = r ^ 2 * K θ r)
    (hK : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius)) :
    CenterResidualSourceCertificate β B
      (centerResidualKernelFilledQuotient K) :=
  FrameKernelDataOn.toLocalSourceCertificate_of_removableCover
    (CanonicalFrameKernelDataOn.of_projectionDomain_of_mixedKernel hD hkernel)
    hradius hscale hcover hK

end DFP.TwoLeg.Mixed
