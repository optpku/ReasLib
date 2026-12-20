/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.Holder.Weighted
import Mathlib.Tactic.FinCases
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.MoserTameProduct
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.FiberNorm.FrameSum
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Bridge.Cross
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.FiberNorm.SliceBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.HomFieldJetDecomposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Tensor

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section SecondOrderInterpInfra


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem continuous_riemannianFiberNormSq_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Integral.L2.SmoothCcTensor g r s) :
    Continuous (fun x => riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x)) := by
  exact S.continuous_riemannianFiberNormSq

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem real_holder_three_nonneg
    (g : SmoothRiemannianMetric I M) (f₁ f₂ f₃ : M → ℝ)
    (hf₁c : Continuous f₁) (hf₂c : Continuous f₂) (hf₃c : Continuous f₃)
    (hf₁0 : ∀ x, 0 ≤ f₁ x) (hf₂0 : ∀ x, 0 ≤ f₂ x) (hf₃0 : ∀ x, 0 ≤ f₃ x)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hABC : α⁻¹ + β⁻¹ + γ⁻¹ = 1) :
    ∫ x, f₁ x * f₂ x * f₃ x ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) ≤
      (∫ x, f₁ x ^ α ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g)) ^
        (1 / α) *
        ((∫ x, f₂ x ^ β ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g))
          ^ (1 / β) *
          (∫ x, f₃ x ^ γ ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g))
            ^ (1 / γ)) := by
  classical
  set μ : MeasureTheory.Measure M :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g with hμ
  have : MeasureTheory.IsFiniteMeasure μ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have h := MeasureTheory.Holder.integral_prod_le (μ := μ)
    Finset.univ ![f₁, f₂, f₃] ![α⁻¹, β⁻¹, γ⁻¹]
    (by intro i _; fin_cases i <;> first | exact hf₁c | exact hf₂c | exact hf₃c)
    (by intro i _; fin_cases i <;> first | exact hf₁0 | exact hf₂0 | exact hf₃0)
    (by intro i _; fin_cases i <;> simp <;> assumption)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hABC)
  simpa [Fin.prod_univ_succ, one_div, mul_assoc] using h

end SecondOrderInterpInfra

end DifferentialGeometry.Analysis.Sobolev.Tensor

end
