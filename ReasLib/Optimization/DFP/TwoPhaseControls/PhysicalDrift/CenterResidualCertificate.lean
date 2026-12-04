/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/CenterResidualSourceCertificate.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterResidual
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.QuotientBounds

/-!
# Certificates for the cubic center residual

A `CenterResidualSourceCertificate` records zero-scale vanishing and a
factorization of the residual by the control scale times the cubed radius away
from the two zero branches. It also provides a continuous kernel on a closed
parameter tube that agrees with the residual quotient on the strict-radius tube.
These data yield a factorization on all branches and a uniform cubic bound via
compactness.
-/

public section

noncomputable section

open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- A certificate for the full-center residual records vanishing at zero scale and cubic
factorization away from zero scale and zero radius. It stores a kernel jointly continuous
on the closed positive-radius parameter tube and equal to the quotient on the strict
interior of that tube. -/
structure CenterResidualSourceCertificate
    (β B : ℝ) (Q : (ℝ × ℝ × ℝ) → ℝ → ℝ) where
  kernel : (ℝ × ℝ × ℝ) → ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  scale_zero : ∀ θ r, θ.1 = 0 →
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
      centerDriftCoefficient θ * r ^ 2 = 0
  punctured_factorization : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
      centerDriftCoefficient θ * r ^ 2 =
      (θ.1 * r ^ (3 : ℕ)) • Q θ r
  kernel_continuous : ContinuousOn
    (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ kernel z.1 z.2)
    (parameterSet β B ×ˢ Set.Icc (-radius) radius)
  quotient_eq_kernel : ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < radius →
    Q θ r = kernel θ r

/-- An all-branch cubic factorization of the center residual gives a source
certificate when its quotient agrees on the strict interior of a positive-radius
parameter tube with a kernel jointly continuous on the closed tube. -/
def CenterResidualSourceCertificate.ofFactorization
    {β B : ℝ} {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (K : (ℝ × ℝ × ℝ) → ℝ → ℝ) (radius : ℝ) (hradius : 0 < radius)
    (hfactor : ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hKcont : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-radius) radius))
    (hQeq : ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < radius → Q θ r = K θ r) :
    CenterResidualSourceCertificate β B Q where
  kernel := K
  radius := radius
  radius_pos := hradius
  scale_zero := by
    intro θ r hθ
    simpa [hθ] using (hfactor θ r)
  punctured_factorization := fun θ r _ _ ↦ hfactor θ r
  kernel_continuous := hKcont
  quotient_eq_kernel := hQeq

/-- The branch identities in a center-residual certificate give the cubic factorization at
every parameter triple and radius, including zero scale and zero radius. -/
theorem CenterResidualSourceCertificate.factorization
    {β B : ℝ} {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (certificate : CenterResidualSourceCertificate β B Q) :
    ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • Q θ r := by
  exact centerResidual_cubicFactorization_of_zeroScale_and_punctured
    certificate.scale_zero certificate.punctured_factorization

/-- A center-residual certificate gives a bound of the form `C * |θ.1| * |r| ^ (3 : ℝ)`
on the norm of the full-center residual, with positive `C` and a positive radius uniform
over the compact parameter set. -/
theorem CenterResidualSourceCertificate.uniformBound
    {β B : ℝ} {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (certificate : CenterResidualSourceCertificate β B Q) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  have hkernel : ∃ δ > 0,
      ContinuousOn
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ certificate.kernel z.1 z.2)
        (parameterSet β B ×ˢ Set.Icc (-δ) δ) ∧
      (∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ → Q θ r = certificate.kernel θ r) := by
    refine ⟨certificate.radius, certificate.radius_pos, certificate.kernel_continuous, ?_⟩
    exact certificate.quotient_eq_kernel
  have hquotient := exists_local_quotient_norm_bound_of_continuousKernel
    β B Q certificate.kernel hkernel
  exact centerResidual_uniformBound_of_cubicFactorization certificate.factorization hquotient

end DFP.TwoLeg.Mixed
