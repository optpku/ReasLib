/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePieceRestriction
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnEndpoints

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.boundary_eq_empty
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B : Set M} (h : IsPLCellOn 0 S B) : B = ∅ := by
  obtain ⟨P, r, u, -, -, -, hB⟩ := h
  simpa only [stdSimplexBoundary_zero, image_empty] using hB

theorem LocallyFinitePLPieceIn.isPLCellOn_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (T : LocallyFinitePLPieceIn E 3 M U) {x : E} (hx : x ∈ T.complex.space) :
    IsPLCellOn 0 {T.map x} ∅ := by
  have hball : IsPLBall 0 ({x} : Set E) :=
    ⟨fun _ => x, isPLHomeomorphOn_const_stdSimplex_fin_one x⟩
  obtain ⟨B, hB⟩ := T.exists_isPLCellOn_image (singleton_subset_iff.mpr hx) (by omega) hball
  rw [image_singleton] at hB
  exact hB.boundary_eq_empty ▸ hB

end DifferentialGeometry.Topology.PiecewiseLinear
