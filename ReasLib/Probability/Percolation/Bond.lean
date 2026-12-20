/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import ReasLib.Combinatorics.SimpleGraph.Lattice

/-!
# Open bonds on the integer lattice

A configuration specifies unordered pairs of sites. Intersecting those pairs
with the nearest-neighbor edges of `ℤ^d` gives the open subgraph for that
configuration. The connection event for two sites consists of configurations
in which the sites are reachable from one another.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 2.
-/

@[expose] public section

open SimpleGraph

universe u

variable {Ω : Type u} {d : ℕ}

/-- The open subgraph at each sample is obtained by intersecting the supplied set of unordered
pairs of lattice sites with the edge set of the nearest-neighbor lattice graph. -/
def openBondGraph
    (openEdges : Ω → Set (Sym2 (LatticePoint d))) : Ω → SimpleGraph (LatticePoint d) :=
  fun ω ↦ fromEdgeSet (openEdges ω ∩ (latticeGraph d).edgeSet)

/-- The bond-percolation connection event on `ℤ^d` consists of the samples for which the two
sites lie in the same connected component of the open subgraph. -/
def bondConnectionEvent
    (openEdges : Ω → Set (Sym2 (LatticePoint d))) :
    LatticePoint d → LatticePoint d → Set Ω :=
  fun x y ↦ {ω | (openBondGraph openEdges ω).Reachable x y}

/-- The bond-percolation connection event is the set of samples at which the second site is
reachable from the first in the open subgraph. -/
theorem bondConnectionEvent_eq_reachable
    (openEdges : Ω → Set (Sym2 (LatticePoint d))) (x y : LatticePoint d) :
    bondConnectionEvent openEdges x y =
      {ω | (openBondGraph openEdges ω).Reachable x y} :=
  rfl
