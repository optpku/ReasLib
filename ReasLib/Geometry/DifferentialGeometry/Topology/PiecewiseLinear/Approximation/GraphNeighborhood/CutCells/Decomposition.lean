/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Approximation.GraphNeighborhood.CutCells.Recognition
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Approximation.GraphNeighborhood.VertexCells.Boundary
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Approximation.GraphNeighborhood.ResidualCells.Boundary
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34GraphFaceBoundary
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34GraphArcBoundaries
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34GraphSplitBoundary
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34GraphPatchBoundary
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Approximation.GraphNeighborhood.EdgeArcs.Boundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem graphCutCell_isCutCellDecomposition
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hU : IsOpen U) (hK : IsCombinatorialManifold 3 𝒦.complex)
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) :
    Section34CutFrame U 𝒦 𝒦' (graphCutCell 𝒦 𝒦')
      (fun l => ⋃ m ∈ section34Face (graphCutCell 𝒦 𝒦') l \ {l},
        graphCutCell 𝒦 𝒦' m) := by
  refine ⟨hK, hsub, hmap, ?_, fun _ => rfl,
    graphCutCell_inter_eq_iUnion_common_faces hsub hmap,
    graphCutCell_subset_eq_or_dim_lt hU hsub hmap hK',
    graphCutCell_cover_and_incidence hsub hmap hK.isCombinatorialManifoldWithBoundary⟩
  intro l
  cases l with
  | vertexBall w =>
      have hV := isPLCellOn_graphVertexCell hsub hmap
        hK'.isCombinatorialManifoldWithBoundary w
      rwa [graphVertexBoundary_eq_iUnion_proper_faces hU hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK'] at hV
  | tetraBall t =>
      exact isPLCellOn_graphResidualTetrahedron_proper_faces hU hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK' t
  | splitDisk e =>
      exact isPLCellOn_section34GraphSplitCell_proper_faces hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK' e
  | faceDisk s => exact isPLCellOn_section34GraphResidualTriangle_proper_faces hsub hmap s
  | patch p => exact isPLCellOn_section34GraphPatch_proper_faces hsub hmap hK' p
  | faceArc a => exact isPLCellOn_section34GraphFaceArc_proper_faces hsub hmap hK' a
  | edgeArc i =>
      exact isPLCellOn_graphEdgeArc_proper_faces hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK' i
  | markedPoint p => exact isPLCellOn_graphMarkedPoint_proper_faces hsub hmap hK' p

end DifferentialGeometry.Topology.PiecewiseLinear
