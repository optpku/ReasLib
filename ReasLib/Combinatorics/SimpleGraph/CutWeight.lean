/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Basic.Real.Basic

/-!
# Real weights of graph cuts

Weights on the edges of a simple graph extend by zero to all unordered
vertex pairs. For a finite graph, the weight of a cut can be summed over
the ordered pairs from the chosen side to its complement, or equivalently
over the unordered cut edges. Exchanging the two sides leaves the weight
unchanged.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.4.
-/

open scoped BigOperators

public section

namespace SimpleGraph

universe u

variable {V : Type u}

section EdgeWeightExtension

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Extend an edge-weight function on `G.edgeSet` to a weight on all unordered vertex pairs by
zero outside `G.edgeSet`. -/
@[expose] def toSym2Weight (w : G.edgeSet → ℝ) : Sym2 V → ℝ :=
  fun e ↦ if h : e ∈ G.edgeSet then w ⟨e, h⟩ else 0

/-- On an actual edge of `G`, `toSym2Weight` recovers the original edge weight. -/
@[simp]
theorem toSym2Weight_apply (w : G.edgeSet → ℝ) (e : G.edgeSet) :
    toSym2Weight G w e = w e := by
  simp [toSym2Weight]

/-- Away from `G.edgeSet`, the zero extension vanishes. -/
@[simp]
theorem toSym2Weight_eq_zero_of_not_mem (w : G.edgeSet → ℝ) {e : Sym2 V}
    (he : e ∉ G.edgeSet) :
    toSym2Weight G w e = 0 := by
  simp [toSym2Weight, he]

/-- The zero extension of nonnegative edge weights is nonnegative on every unordered pair. -/
theorem toSym2Weight_nonneg (w : G.edgeSet → ℝ) (hw : ∀ e : G.edgeSet, 0 ≤ w e) (e : Sym2 V) :
    0 ≤ toSym2Weight G w e := by
  by_cases he : e ∈ G.edgeSet
  · simpa [toSym2Weight, he] using hw ⟨e, he⟩
  · simp [toSym2Weight, he]

end EdgeWeightExtension

section MinimumCut

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The sum of the edge coordinates `x` over the edges crossing the cut side `S`. -/
noncomputable def cutEdgeSum (x : G.edgeSet → ℝ) (S : Finset V) : ℝ :=
  Finset.sum (SimpleGraph.MinimumCut.cutEdges G S) x

/-- `cutEdgeSum G x S` is the sum of `x` over `SimpleGraph.MinimumCut.cutEdges G S`. -/
theorem cutEdgeSum_def
    (x : G.edgeSet → ℝ) (S : Finset V) :
    cutEdgeSum G x S = Finset.sum (SimpleGraph.MinimumCut.cutEdges G S) x := by
  -- This is the defining equation of `cutEdgeSum`.
  rfl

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

namespace MinimumCut

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cut weight is the sum of the edge weights over the cut edges in `cutEdges G S`. -/
theorem cutWeight_eq_sum_cutEdges
    (w : G.edgeSet → ℝ) (S : Finset V) :
    G.cutWeight w S = Finset.sum (cutEdges G S) w := by
  classical
  rw [SimpleGraph.cutWeight_eq_sum_interedges, SimpleGraph.crossingPairs_eq_interedges]
  refine Finset.sum_bij
    (fun uv huv ↦ ⟨s(uv.1, uv.2), by
      rw [SimpleGraph.mem_edgeSet]
      exact
        (SimpleGraph.mk_mem_interedges_iff
          (G := G)
          (s := S)
          (t := SimpleGraph.cutComplement S)
          (a := uv.1)
          (b := uv.2)).1 huv |>.2.2⟩)
    ?_ ?_ ?_ ?_
  · intro uv huv
    rw [mem_cutEdges_iff]
    rcases
      (SimpleGraph.mk_mem_interedges_iff
        (G := G) (s := S) (t := SimpleGraph.cutComplement S) (a := uv.1) (b := uv.2)).1 huv with
      ⟨huS, hvSc, _⟩
    refine ⟨uv.1, huS, uv.2, ?_, rfl⟩
    simpa [SimpleGraph.cutComplement_eq_sdiff] using hvSc
  · intro uv₁ huv₁ uv₂ huv₂ hEq
    have hEq' : s(uv₁.1, uv₁.2) = s(uv₂.1, uv₂.2) := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hEq'
    rcases
      (SimpleGraph.mk_mem_interedges_iff
        (G := G) (s := S) (t := SimpleGraph.cutComplement S) (a := uv₁.1) (b := uv₁.2)).1 huv₁ with
      ⟨hu₁S, hv₁Sc, _⟩
    rcases
      (SimpleGraph.mk_mem_interedges_iff
        (G := G) (s := S) (t := SimpleGraph.cutComplement S) (a := uv₂.1) (b := uv₂.2)).1 huv₂ with
      ⟨hu₂S, hv₂Sc, _⟩
    rcases hEq' with hdir | hswap
    · exact Prod.ext hdir.1 hdir.2
    · exfalso
      have hv₂NotS : uv₂.2 ∉ S := by
        simpa [SimpleGraph.cutComplement_eq_sdiff] using hv₂Sc
      have : uv₁.1 ∉ S := by simpa [hswap.1] using hv₂NotS
      exact this hu₁S
  · intro e he
    rw [mem_cutEdges_iff] at he
    rcases he with ⟨u, huS, v, hvS, hEq⟩
    refine ⟨(u, v), ?_, ?_⟩
    · rw [SimpleGraph.mk_mem_interedges_iff]
      refine ⟨huS, ?_, ?_⟩
      · simpa [SimpleGraph.cutComplement_eq_sdiff] using hvS
      · rw [← SimpleGraph.mem_edgeSet, ← hEq]
        exact e.property
    · apply Subtype.ext
      exact hEq.symm
  · intro uv huv
    have huvAdj :
        G.Adj uv.1 uv.2 := by
      exact
        (SimpleGraph.mk_mem_interedges_iff
          (G := G) (s := S) (t := SimpleGraph.cutComplement S) (a := uv.1) (b := uv.2)).1 huv |>.2.2
    simp [huvAdj]

end MinimumCut

end SimpleGraph

end
