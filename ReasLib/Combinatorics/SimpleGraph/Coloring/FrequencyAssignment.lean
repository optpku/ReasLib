module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring

public section

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-- A frequency assignment by `Fin k` is equivalent to a proper `k`-coloring. -/
theorem frequencyAssignment_feasible_iff_colorable {k : ℕ} :
    (∃ f : V → Fin k, ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v) ↔ G.Colorable k := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨Coloring.mk f fun hAdj ↦ hf hAdj⟩
  · rintro ⟨C⟩
    exact ⟨C, fun {u v} hAdj ↦ C.valid hAdj⟩

/-- The natural indices admitting a frequency assignment are exactly the colorable indices. -/
lemma feasibleAssignmentSet_eq_colorableSet :
    {k : ℕ | ∃ f : V → Fin k, ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v} = {k : ℕ | G.Colorable k} := by
  ext k
  simp [frequencyAssignment_feasible_iff_colorable (G := G)]

/-- For a finite vertex type, the infimum of colorable indices is the natural chromatic number. -/
theorem sInf_colorable_eq_toNat_chromaticNumber [Finite V] (G : SimpleGraph V) :
    sInf {k : ℕ | G.Colorable k} = ENat.toNat G.chromaticNumber := by
  cases nonempty_fintype V
  have hColorable : G.Colorable (Fintype.card V) := G.colorable_of_fintype
  simpa [eq_comm] using congrArg ENat.toNat hColorable.chromaticNumber_eq_sInf

/-- For a finite graph, the least feasible frequency count equals its natural chromatic number. -/
theorem frequencyAssignment_min_eq_chromaticNumber [Finite V] (G : SimpleGraph V) :
    sInf {k : ℕ | ∃ f : V → Fin k, ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v} =
      ENat.toNat G.chromaticNumber := by
  rw [feasibleAssignmentSet_eq_colorableSet (G := G)]
  exact sInf_colorable_eq_toNat_chromaticNumber G

end SimpleGraph

end
