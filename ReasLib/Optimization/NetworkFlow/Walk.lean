/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-!
# Directed walks given by arc lists

A list of arcs forms a walk between specified vertices when the arc
endpoints match in order. The empty walk starts and ends at the same
vertex. The visited vertex list is the starting vertex followed by the
head of each successive arc.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 4.3.1.
-/

public section

namespace NetworkFlow

universe u w

variable {V : Type u} {A : Type w}

/-- A list of arcs is a directed walk from `u` to `v` when consecutive arc endpoints match,
starting at `u` and ending at `v`. -/
@[expose] def IsDirectedWalkFromTo (tail head : A → V) : V → V → List A → Prop
  | u, v, [] => u = v
  | u, v, a :: p => tail a = u ∧ IsDirectedWalkFromTo tail head (head a) v p

/-- The ordered vertex list visited by a directed walk. -/
@[expose] def walkVerticesFrom (head : A → V) (u : V) : List A → List V
  | [] => [u]
  | a :: p => u :: walkVerticesFrom head (head a) p

/-- The visited vertices of a walk are the start vertex followed by the heads of the traversed
arcs. -/
theorem walkVerticesFrom_eq_start_cons_map_head
    {head : A → V} (u : V) (p : List A) :
    walkVerticesFrom head u p = u :: p.map head := by
  induction p generalizing u with
  | nil =>
      simp [walkVerticesFrom]
  | cons a p ih =>
      simp [walkVerticesFrom, ih]

end NetworkFlow
