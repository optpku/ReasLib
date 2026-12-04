module

public import Mathlib.Combinatorics.SimpleGraph.Basic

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
