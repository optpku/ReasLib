/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

theorem ricciTensor_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) (scaleMetric (I := I) c hc g) x v w =
      ricciTensor (I := I) g x v w := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  simp [ricciTensor_apply, ricciEndo, LeviCivita, lcConn_scaleMetric]

theorem ricciSharp_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    ricciSharp (I := I) (scaleMetric c hc g) x = c⁻¹ • ricciSharp (I := I) g x := by
  ext v
  apply DifferentialGeometry.Geometry.Operator.metricFlatLinear_injective (I := I) (scaleMetric c hc g) x
  ext w
  change (scaleMetric c hc g).inner x (ricciSharp (scaleMetric c hc g) x v) w =
    (scaleMetric c hc g).inner x (c⁻¹ • ricciSharp g x v) w
  rw [inner_ricciSharp, ricciTensor_scaleMetric, scaleMetric_inner, map_smul,
    smul_apply, smul_eq_mul, inner_ricciSharp]
  field_simp

end DifferentialGeometry.Geometry.Curvature
