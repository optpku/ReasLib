module

public import ReasLib.Combinatorics.SimpleGraph.CompleteGraphEdges
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import Mathlib.Data.Real.Basic

open Classical

@[expose] public section

/-- The real cut indicator on unordered vertex pairs is zero when both endpoints have the
same membership status in `W`, and one when they lie on opposite sides of `W`. -/
noncomputable def Sym2.cutIndicator {V : Type*} [DecidableEq V] (W : Finset V) : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v : V ↦ if (u ∈ W) = (v ∈ W) then (0 : ℝ) else 1,
      by
        intro u v
        by_cases huv : (u ∈ W) = (v ∈ W) <;> simp [huv, eq_comm]⟩

/-- On the pair `s(u, v)`, the cut indicator tests whether the endpoints have equal
membership statuses in `W`. -/
theorem Sym2.cutIndicator_apply_pair {V : Type*} [DecidableEq V]
    (W : Finset V) (u v : V) :
    Sym2.cutIndicator W s(u, v) = if (u ∈ W) = (v ∈ W) then 0 else 1 := by
  simp [Sym2.cutIndicator]

/-- The cut-incidence vector of `W` on the complete graph is the unordered-pair cut indicator
restricted to its non-diagonal edge coordinates. -/
noncomputable def completeGraphCutIncidenceVector {n : ℕ} (W : Finset (Fin n)) :
    complete_graph_edges n → ℝ :=
  fun e ↦ Sym2.cutIndicator W e.1

/-- On the edge joining `u` and `v`, the complete-graph cut-incidence vector is zero for equal
membership statuses in `W` and one for opposite membership statuses. -/
theorem completeGraphCutIncidenceVector_apply_pair {n : ℕ} (W : Finset (Fin n)) (u v : Fin n)
    (h : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag) :
    completeGraphCutIncidenceVector W ⟨s(u, v), h⟩ =
      if (u ∈ W) = (v ∈ W) then 0 else 1 := by
  exact Sym2.cutIndicator_apply_pair W u v

namespace SimpleGraph.MinimumCut

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `0`-`1` edge indicator of the cut determined by `S`. -/
noncomputable def cutIndicator (S : Finset V) : G.edgeSet → ℝ :=
  fun e ↦ if e ∈ cutEdges G S then 1 else 0

/-- The cut indicator is one on crossing edges and zero on all other ambient edges. -/
theorem cutIndicator_apply (S : Finset V) (e : G.edgeSet) :
    cutIndicator G S e = if e ∈ cutEdges G S then 1 else 0 := by
  rfl

end SimpleGraph.MinimumCut
