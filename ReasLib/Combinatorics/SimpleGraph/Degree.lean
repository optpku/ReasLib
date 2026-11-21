module

public import Mathlib.Combinatorics.SimpleGraph.Finite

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
