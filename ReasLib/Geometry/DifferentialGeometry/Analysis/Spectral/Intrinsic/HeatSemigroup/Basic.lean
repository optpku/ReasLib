/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.HeatSemigroup.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def intrinsicEigenbasis
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    HilbertBasis (TensorEigenIdx g r s) ℝ (TensorL2 r s g) :=
  tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator g r s)

omit [NeZero (Module.finrank ℝ E)] in
private lemma intrinsic_lambda_nonneg (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∀ i : TensorEigenIdx g r s,
      0 ≤ TensorEigenIdx.lambda i :=
  fun i => tensor_lambda_nonneg i

/-- The heat semigroup on square-integrable tensor fields, of any tensor type. -/
def tensorHeatSemigroup (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    QuasiLinear.BoundedC0Semigroup (TensorL2 r s g) :=
  abstractSpectralBoundedC0Semigroup (intrinsicEigenbasis g r s)
    (intrinsic_lambda_nonneg g r s)

theorem tensorHeatSemigroup_inner_eigenbasis
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : TensorL2 r s g)
    (i : TensorEigenIdx g r s) :
    ⟪tensorResolventHilbertEigenbasisSigma
        (tensorResolventL2_isCompactOperator g r s) i,
      tensorHeatSemigroup g r s t u₀⟫_ℝ =
      Real.exp (-(TensorEigenIdx.lambda i) * t) *
        ⟪tensorResolventHilbertEigenbasisSigma
            (tensorResolventL2_isCompactOperator g r s) i,
          u₀⟫_ℝ := by
  exact (intrinsicEigenbasis g r s).heatSemigroup_inner_apply
    (intrinsic_lambda_nonneg g r s) ht u₀ i

theorem tensorHeatSemigroup_hasDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    HasDerivAt
      (fun u : ℝ => tensorHeatSemigroup g r s u u₀)
      (HilbertBasis.heatDerivative
        (tensorResolventHilbertEigenbasisSigma
          (tensorResolventL2_isCompactOperator g r s))
        (TensorEigenIdx.lambda (I := I) (M := M)) t u₀) t :=
  HilbertBasis.hasDerivAt_heatSemigroup_apply
    (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g r s))
    (fun i => tensor_lambda_nonneg i) ht u₀

end Spectral
end Analysis
end DifferentialGeometry

end
