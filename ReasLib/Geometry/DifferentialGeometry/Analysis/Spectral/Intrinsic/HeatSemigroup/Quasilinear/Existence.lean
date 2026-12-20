/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionExistence

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem exists_tensor_quasilinear_heat_mild_solution
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T_0 : TensorL2 r s g)
    {N : TensorL2 r s g → TensorL2 r s g} {L : ℝ≥0} (hN : LipschitzWith L N) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → TensorL2 r s g,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = T_0 ∧
      ∀ t ∈ Set.Icc (0:ℝ) T,
        u t = tensorHeatSemigroup g r s t T_0 +
          ∫ τ in (0:ℝ)..t,
            tensorHeatSemigroup g r s (t - τ) (N (u τ)) := by
  exact semilinear_mild_solution_existence (tensorHeatSemigroup g r s) T_0 hN

theorem tensor_quasilinear_heat_mild_solution_unique
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T_0 : TensorL2 r s g)
    {N : TensorL2 r s g → TensorL2 r s g} {L : ℝ≥0} (hN : LipschitzWith L N)
    {T : ℝ} (hT : 0 < T) (hTL : (L : ℝ) * T < 1)
    {u v : ℝ → TensorL2 r s g}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = tensorHeatSemigroup g r s t T_0 +
        ∫ τ in (0 : ℝ)..t,
          tensorHeatSemigroup g r s (t - τ) (N (u τ)))
    (hv_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      v t = tensorHeatSemigroup g r s t T_0 +
        ∫ τ in (0 : ℝ)..t,
          tensorHeatSemigroup g r s (t - τ) (N (v τ))) :
    Set.EqOn u v (Set.Icc 0 T) := by
  refine semilinear_mild_solution_unique
    (tensorHeatSemigroup g r s) T_0 hN
    hT hTL hu hv ?_ ?_
  · intro t ht
    exact hu_eq t ht
  · intro t ht
    exact hv_eq t ht

end Spectral
end Analysis
end DifferentialGeometry

end
