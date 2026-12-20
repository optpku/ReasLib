/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Lexicographic products of simple graphs

The lexicographic product of two simple graphs places a copy of the second
graph over every vertex of the first. Within a fiber, adjacency comes from
the second graph. Between fibers over adjacent vertices of the first graph,
every pair is joined. The module gives the adjacency criterion on pairs.
Taking both factors to be paths gives the crossed ladder used in the
electrical network application.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

@[expose] public section

namespace SimpleGraph

/-- The lexicographic product of `G` and `H` puts a copy of `H` over each vertex of `G`
and joins every pair of vertices in fibers over adjacent vertices of `G`. -/
def lexProd {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := G.Adj x.1 y.1 ∨ x.1 = y.1 ∧ H.Adj x.2 y.2
  symm.symm x y := by
    rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h₁.symm, h₂.symm⟩
  loopless := ⟨fun x ↦ by
    rintro (h | ⟨_, h⟩)
    · exact G.irrefl h
    · exact H.irrefl h⟩

/-- Two vertices in the lexicographic product are adjacent exactly when their first coordinates
are adjacent in `G`, or their first coordinates agree and their second coordinates are
adjacent in `H`. -/
@[simp]
theorem lexProd_adj {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {x y : α × β} :
    (lexProd G H).Adj x y ↔ G.Adj x.1 y.1 ∨ x.1 = y.1 ∧ H.Adj x.2 y.2 :=
  Iff.rfl

end SimpleGraph
