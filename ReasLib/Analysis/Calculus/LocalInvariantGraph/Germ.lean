/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Constructions.SumProd

/-!
# Transfer of local graph invariance along germs

If two maps on a product agree near a point on a continuous graph, their
restrictions to that graph agree near the corresponding base point.
`invariantGraph_congr_germ` uses this fact to transfer the local forward
invariance equation from one map to the other.
-/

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
