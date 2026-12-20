/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceEnergy
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Regularity.DominatedConvergence

open DifferentialGeometry.Geometry.Curvature
open Manifold MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}
variable (u : CrossScaleField (I := I) (M := M) g r s a T)

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private theorem coeffFun_sq_le_initial_add_integral_norm (hT : 0 < T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2 ≤
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i 0) ^ 2 +
        ∫ τ in Ioc 0 T, ‖u.energyIntegrand i τ‖ := by
  rw [u.perMode_energyIdentity i ht]
  gcongr
  calc
    ∫ s in (0 : ℝ)..t, u.energyIntegrand i s ≤ ‖∫ s in (0 : ℝ)..t, u.energyIntegrand i s‖ := Real.le_norm_self _
    _ ≤ ∫ s in Ioc (0 : ℝ) T, ‖u.energyIntegrand i s‖ :=
      u.norm_intervalIntegral_energyIntegrand_le hT i ht

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleField
