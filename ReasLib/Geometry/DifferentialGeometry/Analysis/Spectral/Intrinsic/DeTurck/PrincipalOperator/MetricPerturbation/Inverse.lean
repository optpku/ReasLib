/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Normed.Operator.InversePerturbation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.Action

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The nonconstant part of the inverse of the perturbed metric action. -/
def inverseMetricPerturbationCorrection (g : SmoothRiemannianMetric I M)
    (s m : ℕ) (T : TensorHs g 0 2 (2 : ℝ)) : TensorHsEnd g (s + 1) m :=
  Ring.inverse (1 + metricPerturbationOperator g s m T) - 1

theorem inverseMetricPerturbationCorrection_mul
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (T : TensorHs g 0 2 (2 : ℝ))
    (hT : ‖metricPerturbationOperator g s m T‖ < 1) :
    (1 + inverseMetricPerturbationCorrection g s m T) *
      (1 + metricPerturbationOperator g s m T) = 1 := by
  rw [inverseMetricPerturbationCorrection, add_comm (1 : TensorHsEnd g (s + 1) m), sub_add_cancel]
  exact Ring.inverse_mul_cancel _ (Ring.isUnit_one_add_of_norm_lt_one hT)

/-- A single H² ball controls the inverse and its Lipschitz constant. -/
theorem exists_inverseMetricPerturbationCorrection_bounds
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      (∀ T, ‖T‖ ≤ ρ → ‖metricPerturbationOperator g s m T‖ ≤ (1 : ℝ) / 2 ∧
        ‖inverseMetricPerturbationCorrection g s m T‖ ≤ C * ‖T‖) ∧
      ∀ T U, ‖T‖ ≤ ρ → ‖U‖ ≤ ρ →
        ‖inverseMetricPerturbationCorrection g s m T -
          inverseMetricPerturbationCorrection g s m U‖ ≤ 2 * C * ‖T - U‖ := by
  let P := metricPerturbationOperator g s m
  obtain ⟨ρ, hρ, hb, hlip⟩ := P.exists_inverse_perturbation_bounds
    (show ‖(1 : TensorHsEnd g (s + 1) m)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
  refine ⟨ρ, 2 * ‖P‖, hρ, by positivity, hb, ?_⟩
  rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
  exact hlip

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
