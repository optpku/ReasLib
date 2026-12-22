/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Torsion
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] in
theorem christoffelCorrection_basepoint_apply
    (g : SmoothRiemannianMetric I M) (α : M) (Y : E) (w : TangentSpace I α) :
    christoffelCorrection (I := I) g α α Y w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                (tangentSpaceModelContinuousLinearEquiv (I := I) α w)) i *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j *
                chartChristoffel (I := I) g α i j k (extChartAt I α α)) •
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
  classical
  rw [christoffelCorrection_apply]
  rw [trivToE_self_apply_tangentSpaceModel (I := I) α w]

omit [NeZero (Module.finrank ℝ E)] in
theorem christoffelCorrection_basepoint_symm
    (g : SmoothRiemannianMetric I M) (α : M) (Y w : TangentSpace I α) :
    christoffelCorrection (I := I) g α α
        (tangentSpaceModelContinuousLinearEquiv (I := I) α Y) w =
      christoffelCorrection (I := I) g α α
        (tangentSpaceModelContinuousLinearEquiv (I := I) α w) Y := by
  classical
  have hsym := christoffelCorrection_symm_cancel (I := I) g α α w Y
  rw [trivToE_self_apply_tangentSpaceModel (I := I) α Y,
    trivToE_self_apply_tangentSpaceModel (I := I) α w] at hsym
  exact hsym

end Connection
end Geometry
end DifferentialGeometry
