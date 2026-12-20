/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
import ReasLib.Topology.Order.Epigraph

/-!
# Epigraph frontiers in `WithLp` products

For any real-valued function on a topological space, every graph point lies
on the frontier of its epigraph. The `WithLp` product version transports this
statement along the homeomorphism with the ordinary product, for any index
`p`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 14.
-/

public section

open scoped ENNReal

/-- The graph point `(x, f x)` lies on the frontier of the epigraph in the `WithLp` product,
for any real-valued function on a topological space. -/
theorem WithLp.mem_frontier_epigraph {E : Type*} [TopologicalSpace E]
    (p : ℝ≥0∞) (f : E → ℝ) (x : E) :
    WithLp.toLp p (x, f x) ∈ frontier {q : WithLp p (E × ℝ) | f q.fst ≤ q.snd} := by
  have hx := _root_.mem_frontier_epigraph (f := f) (s := Set.univ) (x := x) (Set.mem_univ x)
  have hgraph : (x, f x) ∈ frontier {q : E × ℝ | f q.1 ≤ q.2} := by
    simpa only [Set.mem_univ, true_and] using hx
  change WithLp.toLp p (x, f x) ∈
    frontier ((WithLp.homeomorphProd p E ℝ) ⁻¹' {q : E × ℝ | f q.1 ≤ q.2})
  rw [← (WithLp.homeomorphProd p E ℝ).preimage_frontier {q : E × ℝ | f q.1 ≤ q.2}]
  exact hgraph
