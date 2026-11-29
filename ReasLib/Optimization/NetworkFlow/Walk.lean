module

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
