/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterFrame
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterResidual
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.BracketQuotient
import Mathlib.Tactic.Ring

/-!
# Raw bracket control of the physical center residual

The physical center residual subtracts the prescribed quadratic drift from the first
coordinate of the full center displacement along the canonical input path. A raw-frame
bracket certificate expresses this residual as the control scale times the radius
times the bracket with its linear term removed.

A quadratic remainder for the bracket therefore gives a cubic remainder for the
center, including at zero radius or zero control scale. On a compact parameter set,
a uniform bracket expansion and local certificate witnesses bound the resulting
zero-filled cubic quotient.
-/

public section

noncomputable section

open scoped EuclideanSpace Matrix

namespace DFP.TwoLeg.Mixed

/-- The linear-in-radius coefficient whose control-scaled
value is the prescribed quadratic center drift coefficient. -/
@[expose]
def centerBracketCoefficient (θ : ℝ × ℝ × ℝ) : ℝ :=
  -(2 * θ.1 * (6 * θ.2.2 - θ.2.1 + 96) / 9)

/-- The scalar physical center residual along the canonical input path is the full-center
displacement's first coordinate minus the prescribed quadratic drift. -/
@[expose]
def physicalCenterResidual (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
    centerDriftCoefficient θ * r ^ 2

/-- The prescribed center drift coefficient factors through
the control scale and the raw-frame bracket coefficient. -/
theorem centerDriftCoefficient_eq_control_mul_centerBracketCoefficient
    (θ : ℝ × ℝ × ℝ) :
    centerDriftCoefficient θ = θ.1 * centerBracketCoefficient θ := by
  unfold centerDriftCoefficient centerBracketCoefficient
  ring

/-- The raw-frame center residual is a control-radius factor
times the bracket residual, with no division by the radius or scale. -/
theorem CenterRaw.BracketCertificate.centerResidual_eq_controlRadius_mul_bracketResidual
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (certificate : CenterRaw.BracketCertificate θ.1 r (input θ r)) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 =
      (θ.1 * r) *
        (certificate.bracket 0 - centerBracketCoefficient θ * r) := by
  rw [certificate.fullCenterDisplacement_coord_zero_eq_mul_bracket]
  rw [centerDriftCoefficient_eq_control_mul_centerBracketCoefficient]
  ring

/-- A denominator-cleared raw bracket kernel gives the
cubic center residual, including the zero-radius and zero-scale branches. -/
theorem CenterRaw.BracketCertificate.centerResidual_eq_cubicKernel
    {θ : ℝ × ℝ × ℝ} {r K : ℝ}
    (certificate : CenterRaw.BracketCertificate θ.1 r (input θ r))
    (hkernel : certificate.bracket 0 - centerBracketCoefficient θ * r = r ^ 2 * K) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 =
      (θ.1 * r ^ 3) • K := by
  rw [certificate.centerResidual_eq_controlRadius_mul_bracketResidual, hkernel]
  simp only [smul_eq_mul]
  ring

/-- A compact quadratic germ of raw-frame brackets and local
certificate witnesses imply the uniform zero-filled cubic quotient bound for the physical
center residual. -/
theorem centerResidual_zeroFilledQuotient_uniformBound_of_bracketGerm
    {K : Set (ℝ × ℝ × ℝ)}
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hK : IsCompact K)
    (hW : IndependentRadiusTruncatedGerm W K 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hcertificate : ∀ θ ∈ K, ∀ r : ℝ, |r| < δ₀ →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 = W θ r) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖centerBracketZeroFilledQuotient physicalCenterResidual θ r‖ ≤ C := by
  have htransport : ∀ θ ∈ K, ∀ r : ℝ, |r| < δ₀ →
      physicalCenterResidual θ r =
        θ.1 * r * (W θ r - centerBracketCoefficient θ * r) := by
    intro θ hθ r hr
    obtain ⟨certificate, hbracket⟩ := hcertificate θ hθ r hr
    have hres := certificate.centerResidual_eq_controlRadius_mul_bracketResidual
    rw [hbracket] at hres
    simpa only [physicalCenterResidual] using hres
  exact centerBracket_zeroFilledQuotient_uniformBound hK hW δ₀ hδ₀ htransport

end DFP.TwoLeg.Mixed
