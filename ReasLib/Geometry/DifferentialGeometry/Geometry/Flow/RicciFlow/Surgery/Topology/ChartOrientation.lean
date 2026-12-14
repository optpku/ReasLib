import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Homology
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChartSimplexBlend


noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

alias exists_unique_localOrientationClass_from_chart_comparison := _root_.DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.exists_unique_localOrientationClass

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
