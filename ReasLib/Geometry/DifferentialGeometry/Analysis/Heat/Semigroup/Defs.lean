/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.HeatSemigroup.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.EigenBasis

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.QuasiLinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The heat semigroup of the scalar Laplacian on a closed manifold. -/
def heatSemigroup (g : SmoothRiemannianMetric I M) :
    BoundedC0Semigroup (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :=
  abstractSpectralBoundedC0Semigroup (resolventHilbertEigenbasisSigma g)
    (fun i => EigenIdx.lambda_nonneg i)

/-- The action of the heat semigroup followed by a power of the nonnegative Laplacian. -/
def heatPower (g : SmoothRiemannianMetric I M) (k : ℕ) (t : ℝ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (resolventHilbertEigenbasisSigma g).heatPower (fun i => EigenIdx.lambda_nonneg i) k t

@[simp] theorem heatSemigroup_zero (g : SmoothRiemannianMetric I M) :
    heatSemigroup g 0 = ContinuousLinearMap.id ℝ _ :=
  (heatSemigroup g).apply_zero

theorem heatSemigroup_isSelfAdjoint (g : SmoothRiemannianMetric I M) (t : ℝ) :
    IsSelfAdjoint (heatSemigroup g t) :=
  (resolventHilbertEigenbasisSigma g).heatSemigroup_isSelfAdjoint
    (fun i => EigenIdx.lambda_nonneg i) t

theorem heatSemigroup_apply_basis
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (i : EigenIdx g) :
    heatSemigroup g t
        (resolventHilbertEigenbasisSigma g i) =
      Real.exp (-(EigenIdx.lambda i) * t) •
        resolventHilbertEigenbasisSigma g i :=
  (resolventHilbertEigenbasisSigma g).heatSemigroup_apply_basis
    (fun i => EigenIdx.lambda_nonneg i) ht i

end HeatEquation
end Analysis
end DifferentialGeometry

end
