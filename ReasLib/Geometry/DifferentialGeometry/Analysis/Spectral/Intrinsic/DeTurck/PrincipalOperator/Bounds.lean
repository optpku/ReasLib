/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.Inverse
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative

/-! # The DeTurck principal operator on the Sobolev scale

Compose the Hessian with the inverse metric correction on its first
slot and the background trace. The perturbation and the operator
admit estimates on the same ball, for tensors of any covariant rank.
-/

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators NNReal

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The part of the principal operator contributed by a metric perturbation. -/
def lowRegularityPrincipalOperator
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (T : TensorHs g 0 2 (2 : ℝ)) :
    TensorHs g 0 s ((m + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 s (m : ℝ) :=
  (appHs g (s + 2) s m (pureTrace g g s)).comp
    ((inverseMetricPerturbationCorrection g (s + 1) m T).comp
      (iterCovGradHs g s 2 m le_rfl))

theorem lowRegularityPrincipalOperator_bounds
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∃ (ρ : ℝ) (K : ℝ≥0), 0 < ρ ∧
      (∀ T, ‖T‖ ≤ ρ → ‖metricPerturbationOperator g (s + 1) m T‖ ≤ (1 : ℝ) / 2 ∧
        ‖lowRegularityPrincipalOperator g s m T‖ ≤ K * ‖T‖) ∧
      LipschitzOnWith K (lowRegularityPrincipalOperator g s m) {T | ‖T‖ ≤ ρ} := by
  obtain ⟨ρ, C, hρ, hC, hbound, hlip⟩ :=
    exists_inverseMetricPerturbationCorrection_bounds g (s + 1) m
  let A := appHs g (s + 2) s m (pureTrace g g s)
  let D := iterCovGradHs g s 2 m le_rfl
  let K : ℝ≥0 := ⟨‖A‖ * (2 * C) * ‖D‖, by positivity⟩
  have hcomp (B : TensorHsEnd g (s + 2) m) (r : ℝ) (hB : ‖B‖ ≤ 2 * C * r) :
      ‖A.comp (B.comp D)‖ ≤ K * r := by
    refine (A.opNorm_comp_le _).trans ?_
    calc
      _ ≤ ‖A‖ * ((2 * C * r) * ‖D‖) := mul_le_mul_of_nonneg_left
        ((B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _)
      _ = K * r := by change _ = (‖A‖ * (2 * C) * ‖D‖) * r; ring
  refine ⟨ρ, K, hρ, fun T hT => ⟨(hbound T hT).1, ?_⟩, ?_⟩
  · exact hcomp _ _ ((hbound T hT).2.trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ 2 * C) (norm_nonneg _)))
  · apply LipschitzOnWith.of_dist_le_mul
    intro T hT U hU
    rw [dist_eq_norm, dist_eq_norm, lowRegularityPrincipalOperator,
      lowRegularityPrincipalOperator, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp]
    exact hcomp _ _ (hlip T U hT hU)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
