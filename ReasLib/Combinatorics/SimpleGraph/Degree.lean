/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Independence of vertex degree from enumeration

The degree of a vertex is the cardinality of its neighbor set.
`SimpleGraph.degree_eq_of_neighborFintype` shows that two finite-type structures
on the same neighbor set give the same degree. This lets degree computations
use whichever enumeration is convenient, as in the grid graph application.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

namespace SimpleGraph

/-- The degree of a vertex is independent of the two `Fintype` structures used to enumerate
its neighbor set. -/
theorem degree_eq_of_neighborFintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
  calc
    @SimpleGraph.degree V G v inst₁ = @Fintype.card (G.neighborSet v) inst₁ := by
      exact (@SimpleGraph.card_neighborSet_eq_degree V G v inst₁).symm
    _ = @Fintype.card (G.neighborSet v) inst₂ := by
      exact @Fintype.card_congr (G.neighborSet v) (G.neighborSet v) inst₁ inst₂ (Equiv.refl _)
    _ = @SimpleGraph.degree V G v inst₂ := by
      exact @SimpleGraph.card_neighborSet_eq_degree V G v inst₂

end SimpleGraph
