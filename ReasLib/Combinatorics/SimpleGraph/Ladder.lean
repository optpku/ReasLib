/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import ReasLib.Combinatorics.SimpleGraph.LexProd
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.SuccPred.Int

/-!
# Ladder graphs

The bi-infinite ladder has two integer-indexed rows joined by a rung in each
column. It is the Cartesian product of the undirected Hasse graph on the integers
and a two-vertex path.

The module also defines a seven-column ladder as a Cartesian product of paths
and a crossed version as their lexicographic product. In the crossed version
every vertex in one column is joined to both vertices in the next. The two
endpoints of the central rung form the designated boundary.
-/

@[expose] public section

namespace SimpleGraph

/-- Vertices of the bi-infinite ladder, with an integer column and one of two rows. -/
abbrev LadderVertex : Type := ℤ × Fin 2

/-- The bi-infinite ladder graph. Vertices in the same row are joined across adjacent columns,
and each column has a vertical rung. -/
def ladderGraph : SimpleGraph LadderVertex where
  Adj x y :=
    (x.1 = y.1 ∧ (pathGraph 2).Adj x.2 y.2) ∨
      (x.2 = y.2 ∧ |x.1 - y.1| = 1)
  symm.symm x y := by
    rintro (hxy | hxy)
    · exact Or.inl ⟨hxy.1.symm, hxy.2.symm⟩
    · right
      refine ⟨hxy.1.symm, ?_⟩
      rw [abs_sub_comm y.1 x.1]
      exact hxy.2
  loopless := ⟨by
    intro x hx
    rcases hx with (⟨_, hvertical⟩ | ⟨_, hhorizontal⟩)
    · simp at hvertical
    · simp at hhorizontal⟩

/-- Two ladder vertices are adjacent if and only if they lie on the same vertical rung in
different rows or in the same row in neighboring columns. -/
theorem ladderGraph_adj_iff (x y : LadderVertex) :
    ladderGraph.Adj x y ↔
      (x.1 = y.1 ∧ (pathGraph 2).Adj x.2 y.2) ∨
        (x.2 = y.2 ∧ |x.1 - y.1| = 1) :=
  Iff.rfl

/-- The bi-infinite ladder is the box product of the integer Hasse graph and the two-vertex
path graph. -/
theorem ladderGraph_eq_boxProd : ladderGraph = hasse ℤ □ pathGraph 2 := by
  ext x y
  rw [ladderGraph_adj_iff, boxProd_adj, hasse_adj, Order.covBy_iff_add_one_eq,
    Order.covBy_iff_add_one_eq]
  have h : |x.1 - y.1| = 1 ↔ x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := by
    by_cases hnonneg : 0 ≤ x.1 - y.1
    · rw [abs_of_nonneg hnonneg]
      omega
    · rw [abs_of_neg (lt_of_not_ge hnonneg)]
      omega
  simp only [h, and_comm, or_comm]

/-- The upper endpoint of the ladder rung in column zero, at row one. -/
abbrev ladderUpper : LadderVertex := (0, ⟨1, by decide⟩)

/-- The lower endpoint of the ladder rung in column zero, at row zero. -/
abbrev ladderLower : LadderVertex := (0, ⟨0, by decide⟩)

/-- The vertices of a seven-column, two-row ladder, with column as the first coordinate. -/
abbrev Ladder7Vertex := Fin 7 × Fin 2

/-- The seven-column ladder, given by the box product of the seven-vertex path and the
two-vertex path. -/
def ladderGraph7 : SimpleGraph Ladder7Vertex :=
  pathGraph 7 □ pathGraph 2

/-- The seven-column crossed ladder, given by the lexicographic product of the seven-vertex
path and the two-vertex path. Consecutive columns are completely joined, and each column has
a vertical rung. -/
def crossedLadderGraph7 : SimpleGraph Ladder7Vertex :=
  lexProd (pathGraph 7) (pathGraph 2)

/-- The upper endpoint of the central rung, in column three and row one. -/
abbrev ladder7Upper : Ladder7Vertex := (⟨3, by decide⟩, ⟨1, by decide⟩)

/-- The lower endpoint of the central rung, in column three and row zero. -/
abbrev ladder7Lower : Ladder7Vertex := (⟨3, by decide⟩, ⟨0, by decide⟩)

/-- The boundary of the seven-column ladder consisting of the two endpoints of its central rung. -/
def ladder7Boundary : Set Ladder7Vertex := {ladder7Upper, ladder7Lower}

end SimpleGraph
