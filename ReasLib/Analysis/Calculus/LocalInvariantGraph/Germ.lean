module

public import Mathlib.Topology.Constructions.SumProd

public section

open Filter
open scoped Topology

namespace LocalInvariantGraph

/-- If two maps agree as germs at `(a, ζ a)` and `ζ` is continuous at `a`,
then the local forward-invariance equation for the graph of `ζ` transfers
from `S` to `F` near `a`. -/
theorem invariantGraph_congr_germ {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {ζ : A → B} {F S : A × B → A × B}
    (hζ : ContinuousAt ζ a) (hFS : F =ᶠ[𝓝 (a, ζ a)] S)
    (hS : (fun u ↦ (S (u, ζ u)).2) =ᶠ[𝓝 a] fun u ↦ ζ (S (u, ζ u)).1) :
    (fun u ↦ (F (u, ζ u)).2) =ᶠ[𝓝 a] fun u ↦ ζ (F (u, ζ u)).1 := by
  have hgraph : Tendsto (fun u ↦ (u, ζ u)) (𝓝 a) (𝓝 (a, ζ a)) :=
    tendsto_id.prodMk_nhds hζ
  have hEq : (fun u ↦ F (u, ζ u)) =ᶠ[𝓝 a] fun u ↦ S (u, ζ u) :=
    hFS.comp_tendsto hgraph
  filter_upwards [hS, hEq] with u hu heq
  simpa only [heq] using hu

end LocalInvariantGraph
