/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UrysohnsLemma
public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Lean.PrivateAccess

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

section

/- A real sequence converges from a starting index when every positive error bounds all sufficiently late absolute differences. -/
open Filter

/- A sequence is a subsequence from a starting index when a strictly increasing index map stays above that index and produces the sequence. -/
universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/- A sequential cluster point has a strictly increasing subsequence whose distances to
that point converge to zero. -/
end

end

open Set Filter Topology Bornology

/- A bounded sequence with vanishing successive distances has a connected cluster
set in any proper metric space. The statement is independent of optimization,
linear structure, and the particular norm chosen on a product. -/
alias Bornology.IsBounded.isConnected_setOf_mapClusterPt := _root_.Bornology.IsBounded.isConnected_clusterSet_of_tendsto_dist_succ
