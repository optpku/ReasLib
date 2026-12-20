/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondOrderSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Application
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

theorem lower_jet_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ₀ : SmoothCcTensor g 2 2) (Φ₁ : SmoothCcTensor g 3 2)
        (U : SmoothCcTensor g 0 2) (A₀ A₁ : ℝ),
        0 ≤ A₀ → 0 ≤ A₁ →
        covariantJetNormSq g 1 Φ₀ ≤ A₀ ^ 2 →
        covariantJetNormSq g 2 Φ₁ ≤ A₁ ^ 2 →
        ‖ccTensorToHs g 2 (1 : ℝ)
            (operatorFieldApply g 2 2 Φ₀ U +
              operatorFieldApply g 3 2 Φ₁
                (covGrad g 0 2 U))‖ ≤
          C * (A₀ + A₁) *
            ‖ccTensorToHs g 2 (2 : ℝ) U‖ := by
  obtain ⟨C₀, hC₀, hzero⟩ := operator_field_application_h1_h2_to_h1_bound hDim g 2 2
  obtain ⟨C₁, hC₁, hone⟩ :=
    exists_ccTensorToHs_operatorFieldApply_iteratedCovGrad_le hDim g 2 2 1 1
      (σ := 2) (τ := 1) (by decide) (by norm_num) (by norm_num)
  refine ⟨C₀ + C₁, by positivity, fun Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁ => ?_⟩
  rw [ccTensorToHs_add]
  refine (norm_add_le _ _).trans ((add_le_add (hzero Φ₀ U A₀ hA₀ hΦ₀)
    (hone Φ₁ U A₁ hA₁ hΦ₁)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by
    nlinarith [mul_nonneg hC₀ hA₁, mul_nonneg hC₁ hA₀]) (norm_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
