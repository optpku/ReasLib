/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/RawFrameCertificateAdapter.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterResidual
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.WeightedCenterBracketGerm
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterResidual
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.WeightedCenterBracketGerm

public section

noncomputable section

open scoped Matrix

namespace DFP.TwoLeg.Mixed

namespace CenterRaw

/-!
Signed comparisons of the oriented frame and the second displacement yield raw
bracket certificates. Their bracket coordinates determine the denominator-cleared
center residual and give quotient bounds under bracket germ hypotheses.
-/

/-- Simultaneous negation of the frame and second normalized
displacement leaves the weighted center bracket unchanged. -/
theorem weightedCenterBracket_neg_frame_neg_displacement
    (F : Matrix (Fin 2) (Fin 2) ℝ) (u₀ u₁ : Fin 2 → ℝ) :
    weightedCenterBracket (-F) u₀ (-u₁) = weightedCenterBracket F u₀ u₁ := by
  ext i
  fin_cases i
  · simp [weightedCenterBracket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [weightedCenterBracket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- An orthogonal reference frame, signed frame and second-displacement data, and a
radius-scaled first displacement give a raw bracket certificate whose bracket
coordinate equals the supplied value `W`. -/
theorem bracketCertificate_of_signedFrameData
    {b r : ℝ} {state : ℝ × ℝ × ℝ}
    {F : Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : Fin 2 → ℝ} {W : ℝ}
    (horth : F * F.transpose = 1)
    (hbranch :
      (CenterRaw.firstFrame b state = F ∧
        (CenterRaw.secondStep b state).2.2 = r • u₁) ∨
      (CenterRaw.firstFrame b state = -F ∧
        (CenterRaw.secondStep b state).2.2 = r • (-u₁)))
    (hfirst : (CenterRaw.firstStep b state).2.2 = r • u₀)
    (hbracket : (weightedCenterBracket F u₀ u₁) 0 = W) :
    ∃ certificate : CenterRaw.BracketCertificate b r state,
      certificate.bracket 0 = W := by
  rcases hbranch with ⟨hframe, hsecond⟩ | ⟨hframe, hsecond⟩
  · have horthActual :
        CenterRaw.firstFrame b state * (CenterRaw.firstFrame b state).transpose = 1 := by
      rw [hframe]
      exact horth
    let certificate : CenterRaw.BracketCertificate b r state :=
      { firstNormalized := u₀
        secondNormalized := u₁
        frame_orthogonal := horthActual
        first_displacement := hfirst
        second_displacement := hsecond }
    have hcertificate : certificate.bracket 0 = W := by
      calc
        certificate.bracket 0 =
            (weightedCenterBracket (CenterRaw.firstFrame b state) u₀ u₁) 0 := by
          rfl
        _ = (weightedCenterBracket F u₀ u₁) 0 := by rw [hframe]
        _ = W := hbracket
    exact ⟨certificate, hcertificate⟩
  · have horthActual :
        CenterRaw.firstFrame b state * (CenterRaw.firstFrame b state).transpose = 1 := by
      rw [hframe]
      simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using horth
    let certificate : CenterRaw.BracketCertificate b r state :=
      { firstNormalized := u₀
        secondNormalized := -u₁
        frame_orthogonal := horthActual
        first_displacement := hfirst
        second_displacement := hsecond }
    have hcertificate : certificate.bracket 0 = W := by
      calc
        certificate.bracket 0 =
            (weightedCenterBracket (CenterRaw.firstFrame b state) u₀ (-u₁)) 0 := by
          rfl
        _ = (weightedCenterBracket (-F) u₀ (-u₁)) 0 := by rw [hframe]
        _ = (weightedCenterBracket F u₀ u₁) 0 := by
          rw [weightedCenterBracket_neg_frame_neg_displacement]
        _ = W := hbracket
    exact ⟨certificate, hcertificate⟩

end CenterRaw

/-- The canonical weighted center bracket has a quadratic germ with linear
coefficient `centerBracketCoefficient θ` and quadratic coefficient determined
by the first two coefficients of the second displacement scale. -/
theorem canonicalCenterBracket_quadraticGerm_of_centerScale
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm (canonicalCenterBracket θ) 0
      (centerBracketCoefficient θ)
      (canonicalCenterBracketQuadraticCoeff θ
        (centerSecondDisplacementScaleLinearCoeff θ)
        (centerSecondDisplacementScaleQuadraticCoeff θ)) := by
  have hscale := centerSecondDisplacementScale_quadraticGerm θ
  have hcanonical := canonicalCenterBracket_quadraticGerm_of_scaleCertificate θ hscale
  apply hcanonical.congrCoefficients
  · rfl
  · dsimp only [canonicalCenterBracketLinearCoeff,
      centerSecondDisplacementCoordinateLinearCoeff,
      centerSecondDisplacementScaleLinearCoeff,
      WeightedCenterBracket.secondDisplacementScaleLinear,
      centerBracketCoefficient]
    ring
  · rfl

/-- Joint `C³` regularity along the zero-radius section gives the canonical bracket
a truncated germ of order two with zero constant term and the prescribed linear
coefficient. -/
theorem canonicalCenterBracket_truncatedGerm_of_regular
    {K : Set (ℝ × ℝ × ℝ)}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry canonicalCenterBracket) (θ, 0)) :
    IndependentRadiusTruncatedGerm canonicalCenterBracket K 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n) := by
  refine WeightedCenterBracket.truncatedGerm_of_coordZero_quadraticGerm
    (c := fun θ ↦ canonicalCenterBracketQuadraticCoeff θ
      (centerSecondDisplacementScaleLinearCoeff θ)
      (centerSecondDisplacementScaleQuadraticCoeff θ)) hregular ?_
  intro θ hθ
  exact canonicalCenterBracket_quadraticGerm_of_centerScale θ

/-- For an orthogonal reference frame, simultaneous sign changes of the actual frame and
second normalized displacement preserve the bracket coordinate. If that coordinate is
`W` and both raw displacements have the prescribed radius scaling, the physical center
residual is the control times the radius times the bracket residual. -/
theorem centerResidual_eq_mul_bracketResidual_of_signedData
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    {F : Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : Fin 2 → ℝ} {W : ℝ}
    (horth : F * F.transpose = 1)
    (hbranch :
      (CenterRaw.firstFrame θ.1 (input θ r) = F ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • u₁) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • (-u₁)))
    (hfirst :
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀)
    (hbracket : (weightedCenterBracket F u₀ u₁) 0 = W) :
    physicalCenterResidual θ r =
      (θ.1 * r) * (W - centerBracketCoefficient θ * r) := by
  obtain ⟨certificate, hcertificate⟩ :=
    CenterRaw.bracketCertificate_of_signedFrameData
      (F := F) (u₀ := u₀) (u₁ := u₁) (W := W)
      horth hbranch hfirst hbracket
  have hres := certificate.centerResidual_eq_controlRadius_mul_bracketResidual
  rw [hcertificate] at hres
  simpa only [physicalCenterResidual] using hres

/-- Signed comparison with the orthogonal canonical frame and its normalized
displacements gives the center-residual factorization by the canonical bracket. -/
theorem centerResidual_eq_mul_bracketResidual_of_signedFrame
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
    physicalCenterResidual θ r =
      (θ.1 * r) *
        (canonicalCenterBracket θ r - centerBracketCoefficient θ * r) := by
  have hbracket :
      (weightedCenterBracket (canonicalFirstFrame θ r)
        (canonicalFirstNormalizedDisplacement θ r)
        (canonicalSecondNormalizedDisplacement θ r)) 0 =
        canonicalCenterBracket θ r := by
    rfl
  exact centerResidual_eq_mul_bracketResidual_of_signedData horth hbranch hfirst hbracket

/-- Signed frame and displacement data, orthogonality, and the bracket coordinate
identity on the full tube `|r| < δ` give the physical center-residual factorization
there, with the zero-control and zero-radius cases supplied by vanishing hypotheses. -/
theorem centerResidual_eq_mul_bracketResidual_of_branchData
    {K : Set (ℝ × ℝ × ℝ)}
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ}
    {δ : ℝ}
    (hscale : ∀ θ, θ ∈ K → ∀ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hradius : ∀ θ, θ ∈ K → physicalCenterResidual θ 0 = 0)
    (horth : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      F θ r * (F θ r).transpose = 1)
    (hbranch : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      (CenterRaw.firstFrame θ.1 (input θ r) = F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • u₁ θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • (-(u₁ θ r))))
    (hfirst : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀ θ r)
    (hbracket : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      (weightedCenterBracket (F θ r) (u₀ θ r) (u₁ θ r)) 0 = W θ r) :
    ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      physicalCenterResidual θ r =
        (θ.1 * r) * (W θ r - centerBracketCoefficient θ * r) := by
  intro θ hθ r hr
  by_cases hθzero : θ.1 = 0
  · rw [hscale θ hθ r hθzero, hθzero]
    simp
  · by_cases hrzero : r = 0
    · subst r
      rw [hradius θ hθ]
      simp
    · exact centerResidual_eq_mul_bracketResidual_of_signedData
        (horth θ hθ r hr) (hbranch θ hθ r hr) (hfirst θ hθ r hr)
        (hbracket θ hθ r hr)

/-- On the full tube `|r| < δ`, the signed-branch bracket factorization and the
quadratic kernel identity give the physical center residual as the control times
the cube of the radius times the kernel `Q`, without division. -/
theorem centerResidual_eq_cubicKernel_of_branchData
    {K : Set (ℝ × ℝ × ℝ)}
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ}
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {δ : ℝ}
    (hscale : ∀ θ, θ ∈ K → ∀ r, θ.1 = 0 → physicalCenterResidual θ r = 0)
    (hradius : ∀ θ, θ ∈ K → physicalCenterResidual θ 0 = 0)
    (horth : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      F θ r * (F θ r).transpose = 1)
    (hbranch : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      (CenterRaw.firstFrame θ.1 (input θ r) = F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • u₁ θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • (-(u₁ θ r))))
    (hfirst : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀ θ r)
    (hbracket : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      (weightedCenterBracket (F θ r) (u₀ θ r) (u₁ θ r)) 0 = W θ r)
    (hkernel : ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      W θ r - centerBracketCoefficient θ * r = r ^ 2 * Q θ r) :
    ∀ θ, θ ∈ K → ∀ r, |r| < δ →
      physicalCenterResidual θ r = (θ.1 * r ^ 3) • Q θ r := by
  intro θ hθ r hr
  have hbracket := centerResidual_eq_mul_bracketResidual_of_branchData
    (W := W) (F := F) (u₀ := u₀) (u₁ := u₁) hscale hradius horth hbranch hfirst hbracket
  rw [hbracket θ hθ r hr, hkernel θ hθ r hr]
  simp only [smul_eq_mul]
  ring

/-- On a compact parameter set, a truncated bracket germ and signed raw-frame data
give a uniform bound on the zero-filled center-residual quotient near radius zero. -/
theorem centerResidual_zeroFilledQuotient_uniformBound_of_signedFrameData
    {K : Set (ℝ × ℝ × ℝ)}
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ}
    (hK : IsCompact K)
    (hW : IndependentRadiusTruncatedGerm W K 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (horth : ∀ θ, θ ∈ K → F θ * (F θ).transpose = 1)
    (hbranch : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (CenterRaw.firstFrame θ.1 (input θ r) = F θ ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • u₁ θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F θ ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • (-(u₁ θ r))))
    (hfirst : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀ θ r)
    (hbracket : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (weightedCenterBracket (F θ) (u₀ θ r) (u₁ θ r)) 0 = W θ r) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤ C := by
  have hcertificate : ∀ θ ∈ K, ∀ r : ℝ, |r| < δ₀ →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 = W θ r := by
    intro θ hθ r hr
    exact CenterRaw.bracketCertificate_of_signedFrameData
      (horth θ hθ) (hbranch θ hθ r hr) (hfirst θ hθ r hr)
      (hbracket θ hθ r hr)
  exact centerResidual_zeroFilledQuotient_uniformBound_of_bracketGerm
    hK hW δ₀ hδ₀ hcertificate

/-- A truncated bracket germ on a compact parameter set gives a uniform bound on
the zero-filled center-residual quotient for signed frames that vary with the
radius, as in the canonical eigenframe along a mixed parameter path. -/
theorem centerResidual_quotient_bound_of_radiusDependentFrame
    {K : Set (ℝ × ℝ × ℝ)}
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ}
    (hK : IsCompact K)
    (hW : IndependentRadiusTruncatedGerm W K 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (horth : ∀ θ, θ ∈ K → ∀ r : ℝ,
      F θ r * (F θ r).transpose = 1)
    (hbranch : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (CenterRaw.firstFrame θ.1 (input θ r) = F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • u₁ θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • (-(u₁ θ r))))
    (hfirst : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀ θ r)
    (hbracket : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (weightedCenterBracket (F θ r) (u₀ θ r) (u₁ θ r)) 0 = W θ r) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤ C := by
  have hcertificate : ∀ θ ∈ K, ∀ r : ℝ, |r| < δ₀ →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 = W θ r := by
    intro θ hθ r hr
    exact CenterRaw.bracketCertificate_of_signedFrameData
      (horth θ hθ r) (hbranch θ hθ r hr) (hfirst θ hθ r hr)
      (hbracket θ hθ r hr)
  exact centerResidual_zeroFilledQuotient_uniformBound_of_bracketGerm
    hK hW δ₀ hδ₀ hcertificate

/-- Joint regularity and a quadratic bracket germ on a compact parameter set provide
a uniform bound on the zero-filled center-residual quotient when the signed
orthogonal frame depends on radius. -/
theorem centerResidual_zeroFilledQuotient_uniformBound_of_radiusFrameGerm
    {K : Set (ℝ × ℝ × ℝ)}
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : (ℝ × ℝ × ℝ) → ℝ → Fin 2 → ℝ}
    {c : (ℝ × ℝ × ℝ) → ℝ}
    (hK : IsCompact K)
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry W) (θ, 0))
    (hgerm : ∀ θ, θ ∈ K →
      HasQuadraticGerm (W θ) 0 (centerBracketCoefficient θ)
        (c θ))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (horth : ∀ θ, θ ∈ K → ∀ r : ℝ,
      F θ r * (F θ r).transpose = 1)
    (hbranch : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (CenterRaw.firstFrame θ.1 (input θ r) = F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • u₁ θ r) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F θ r ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 = r • (-(u₁ θ r))))
    (hfirst : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀ θ r)
    (hbracket : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      (weightedCenterBracket (F θ r) (u₀ θ r) (u₁ θ r)) 0 = W θ r) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤ C := by
  have hW : IndependentRadiusTruncatedGerm W K 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n) := by
    apply WeightedCenterBracket.truncatedGerm_of_coordZero_quadraticGerm hregular
    exact hgerm
  exact centerResidual_quotient_bound_of_radiusDependentFrame
    hK hW δ₀ hδ₀ horth hbranch hfirst hbracket

end DFP.TwoLeg.Mixed
