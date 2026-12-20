/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import ReasLib.Data.Int.LatticePoint

/-!
# The nearest-neighbor graph on the integer lattice

`latticeGraph d` has the points of the integer lattice ℤ^d as its vertices.
A single step changes exactly one coordinate by one unit in either
direction and leaves the other coordinates fixed. This symmetric, loopless
relation gives the underlying graph for bond percolation on ℤ^d.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 2.
-/

@[expose] public section

variable {d : ℕ}

section

-- Module visibility justification: the public graph must unfold through the private coordinate
-- relation, and its constructor uses the two private proofs of the graph laws.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- Two integer lattice sites differ by one unit in exactly one coordinate and agree elsewhere. -/
private def latticeAdj (d : ℕ) (x y : LatticePoint d) : Prop :=
  ∃ i : Fin d, Int.natAbs (x i - y i) = 1 ∧ ∀ j : Fin d, j ≠ i → x j = y j

/-- The unit-coordinate difference relation is symmetric. -/
private theorem latticeAdj_symm (d : ℕ) : Std.Symm (latticeAdj d) := by
  constructor
  intro x y hxy
  rcases hxy with ⟨i, hi, hxy⟩
  refine ⟨i, ?_, ?_⟩
  · have hneg : y i - x i = -(x i - y i) := by omega
    rw [hneg, Int.natAbs_neg]
    exact hi
  · intro j hj
    exact (hxy j hj).symm

/-- A lattice site cannot differ from itself by one unit in any coordinate. -/
private theorem latticeAdj_irrefl (d : ℕ) : Std.Irrefl (latticeAdj d) := by
  exact ⟨fun x ↦ by
    rintro ⟨i, hi, _⟩
    simp at hi⟩

/-- The nearest-neighbor graph on `ℤ^d`. Two sites are adjacent when their signed difference is
`+1` or `−1` in one coordinate and they agree in every other coordinate. -/
def latticeGraph (d : ℕ) : SimpleGraph (LatticePoint d) where
  Adj := latticeAdj d
  symm := latticeAdj_symm d
  loopless := latticeAdj_irrefl d

end

/-- Adjacency in `latticeGraph d` is the nearest-neighbor relation on `ℤ^d`: the absolute
coordinate difference is one at a single coordinate, and the sites agree elsewhere. -/
theorem latticeGraph_adj_iff (x y : LatticePoint d) :
    (latticeGraph d).Adj x y ↔
      ∃ i : Fin d, Int.natAbs (x i - y i) = 1 ∧ ∀ j : Fin d, j ≠ i → x j = y j :=
  Iff.rfl
