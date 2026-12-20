/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.CoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondOrderSobolevBound

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- The smooth principal coefficient acts from H^(m+2) to H^m. -/
def principalCometricOperator (g₀ g₁ : SmoothRiemannianMetric I M) (m : ℕ) :
    TensorHs g₀ 0 2 ((m + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g₀ 0 2 (m : ℝ) :=
  covariantDifferentialOperatorHs g₀ 2 2 2 m le_rfl (deTurckPrincipalCometricCoeff g₀ g₁)

theorem principalCometricOperator_norm_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) (m : ℕ) (hm : m ≤ 2) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g₀ 0 2) (g₁ : SmoothRiemannianMetric I M),
        ‖ccTensorToHs g₀ 2 (2 : ℝ) T‖ ≤ ρ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm g₀ T y v w) →
        ‖principalCometricOperator g₀ g₁ m‖ ≤
          C * ‖ccTensorToHs g₀ 2 (2 : ℝ) T‖ := by
  obtain ⟨ρ, Ccoeff, hρ, hCcoeff, hcoeff⟩ :=
    exists_deTurckPrincipalCometricCoefficient_secondOrder_bound hDim g₀
  obtain ⟨Capp, hCapp, happ⟩ :=
    covariantDifferentialOperatorHs_norm_of_secondOrderJet hDim g₀ 2 2 2 m hm le_rfl
  refine ⟨ρ, Capp * Ccoeff, hρ, mul_nonneg hCapp hCcoeff, fun T g₁ hT htie => ?_⟩
  rw [mul_assoc]
  exact happ _ _ (mul_nonneg hCcoeff (norm_nonneg _)) (hcoeff T g₁ hT htie).2

theorem principalCometricOperator_apply_smoothCore
    (g₀ g₁ : SmoothRiemannianMetric I M) (m : ℕ)
    (U : SmoothCcTensor g₀ 0 2) :
    principalCometricOperator g₀ g₁ m
        (ccTensorToHs g₀ 2 ((m + 2 : ℕ) : ℝ) U) =
      ccTensorToHs g₀ 2 (m : ℝ) (deTurckPrincipalCometricTerm g₀ g₁ U) :=
  covariantDifferentialOperatorHs_apply_ccTensorToHs g₀ 2 2 2 m le_rfl _ U

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
