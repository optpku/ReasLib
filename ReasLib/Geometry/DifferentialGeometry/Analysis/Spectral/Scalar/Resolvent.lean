/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.VariationalLaplacian
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.OnManifold
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.NormEquivalence
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Positive


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def resolventL2 (g : SmoothRiemannianMetric I M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (H1ComplToLp (I := I) (M := M) g).comp (resolvent (I := I) (M := M) g)

@[simp] lemma resolventL2_apply (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    resolventL2 (I := I) (M := M) g f =
      H1ComplToLp (I := I) (M := M) g (resolvent (I := I) (M := M) g f) := rfl

theorem resolventL2_eq_adjoint_comp (g : SmoothRiemannianMetric I M) :
    resolventL2 g = (resolvent g).adjoint.comp (resolvent g) := by
  rw [adjoint_resolvent]
  rfl

theorem resolventL2_isPositive (g : SmoothRiemannianMetric I M) :
    (resolventL2 g).IsPositive := by
  rw [resolventL2_eq_adjoint_comp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem resolventL2_symm
    (g : SmoothRiemannianMetric I M)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ⟪resolventL2 (I := I) (M := M) g f, h⟫_ℝ =
      ⟪f, resolventL2 (I := I) (M := M) g h⟫_ℝ := by
  exact (resolventL2_isPositive g).isSymmetric f h

theorem resolventL2_isSelfAdjoint (g : SmoothRiemannianMetric I M) :
    IsSelfAdjoint (resolventL2 (I := I) (M := M) g) := by
  exact (resolventL2_isPositive g).isSelfAdjoint

end Laplacian
end Analysis
end DifferentialGeometry

end
