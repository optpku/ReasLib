module

public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Data.Real.Basic

open scoped BigOperators

public section

namespace SimpleGraph

universe u

variable {V : Type u}

section MinimumCut

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The crossing ordered vertex pairs of a cut side, formed from graph interedges. -/
def crossingPairs (S : Finset V) : Finset (V × V) :=
  G.interedges S (SimpleGraph.cutComplement S)

/-- The crossing-pair construction is definitionally the graph interedges between a side and its complement. -/
theorem crossingPairs_eq_interedges
    (S : Finset V) :
    G.crossingPairs S = G.interedges S (SimpleGraph.cutComplement S) := by
  rfl

/-- The real-valued weight of a cut side, obtained by summing weights of crossing edges. -/
noncomputable def cutWeight (w : G.edgeSet → ℝ) (S : Finset V) : ℝ :=
  (G.crossingPairs S).sum fun uv ↦
    if h : G.Adj uv.1 uv.2 then
      w ⟨s(uv.1, uv.2), by simpa [SimpleGraph.mem_edgeSet] using h⟩
    else
      0

/-- The cut-weight definition expands to its crossing-pair sum. -/
theorem cutWeight_eq_sum_interedges
    (w : G.edgeSet → ℝ) (S : Finset V) :
    G.cutWeight w S =
      (G.crossingPairs S).sum fun uv ↦
        if h : G.Adj uv.1 uv.2 then
          w ⟨s(uv.1, uv.2), by simpa [SimpleGraph.mem_edgeSet] using h⟩
        else
          0 := by
  rfl

/-- The weight of a cut side equals the weight of its complementary side. -/
theorem cutWeight_compl
    (w : G.edgeSet → ℝ) (S : Finset V) :
    G.cutWeight w (SimpleGraph.cutComplement S) = G.cutWeight w S := by
  classical
  have hcompl : SimpleGraph.cutComplement (SimpleGraph.cutComplement S) = S := by
    ext v
    simp [SimpleGraph.cutComplement_eq_sdiff]
  rw [cutWeight_eq_sum_interedges, cutWeight_eq_sum_interedges]
  rw [crossingPairs_eq_interedges, crossingPairs_eq_interedges, hcompl]
  refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
  · intro uv
    exact G.swap_mem_interedges_iff.symm
  · intro uv huv
    by_cases hadj : G.Adj uv.1 uv.2
    · have hswap : G.Adj uv.2 uv.1 := by
        simpa [SimpleGraph.adj_comm] using hadj
      have hedge :
          (⟨s(uv.1, uv.2), by simpa [SimpleGraph.mem_edgeSet] using hadj⟩ : G.edgeSet) =
            ⟨s(uv.2, uv.1), by simpa [SimpleGraph.mem_edgeSet] using hswap⟩ := by
        apply Subtype.ext
        exact Sym2.eq_swap
      simp [Equiv.prodComm, Prod.swap, hadj, hswap, hedge]
    · have hswap : ¬ G.Adj uv.2 uv.1 := by
        simpa [SimpleGraph.adj_comm] using hadj
      simp [Equiv.prodComm, Prod.swap, hadj, hswap]

end MinimumCut

end SimpleGraph

end
