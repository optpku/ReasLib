/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.MetricSpace.Sequence

/-!
# Connected cluster sets of sequences

In a proper metric space, the cluster points of a bounded sequence form
a connected set if the distances between successive terms tend to zero.
The range has compact closure. If the cluster set could be separated into
two nonempty closed pieces, uniform continuity of a separating function
on that closure would force all sufficiently late terms to stay on one
side, contradicting the presence of cluster points on both sides.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces* (2017), Chapter 1.
-/

@[expose] public section

open Set Filter Topology Bornology

/-- A bounded sequence with vanishing successive distances has a connected cluster
set in any proper metric space. The statement is independent of optimization,
linear structure, and the particular norm chosen on a product. -/
theorem Bornology.IsBounded.isConnected_setOf_mapClusterPt
    {X : Type*} [MetricSpace X] [ProperSpace X] {u : ℕ → X}
    (hb : IsBounded (range u))
    (hstep : Tendsto (fun n => dist (u (n+1)) (u n)) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} := by
  exact hb.isConnected_clusterSet_of_tendsto_dist_succ hstep
