/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CompleteGraphEdges
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Coordinates of graph cuts

The real indicator of a cut is one on edges whose endpoints lie on opposite
sides and zero elsewhere. In a complete graph the cut vector is unchanged when
the sides are exchanged. Its coordinates on edges incident to a fixed vertex
determine the full vector.

The file describes boundary edges and edges induced by a vertex set in
complete-graph coordinates. The subtour-elimination expression is the sum
of the edge weights over the boundary, equivalently the dot product with
the cut vector.
-/

open Classical SimpleGraph
open scoped BigOperators Matrix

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

/-- Complementing a cut does not change its cut-incidence vector. -/
theorem completeGraphCutIncidenceVector_compl {n : ℕ} (W : Finset (Fin n)) :
    completeGraphCutIncidenceVector (Finset.univ \ W) = completeGraphCutIncidenceVector W := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      -- Passing to the complement flips both endpoint-membership booleans, so the xor test is
      -- unchanged.
      rw [completeGraphCutIncidenceVector_apply_pair (Finset.univ \ W) u v he]
      rw [completeGraphCutIncidenceVector_apply_pair W u v he]
      by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [hu, hv]

namespace CompleteGraphCut

/-- The cut-incidence value attached to an ordered pair of vertices is symmetric in the two
vertices. -/
theorem incidenceValue_symm {n : ℕ} (W : Finset (Fin n)) (u v : Fin n) :
    (if (u ∈ W) = (v ∈ W) then (0 : ℝ) else 1) =
      (if (v ∈ W) = (u ∈ W) then (0 : ℝ) else 1) := by
  -- Swapping the two endpoints does not change the equality test.
  by_cases huv : (u ∈ W) = (v ∈ W) <;> simp [huv, eq_comm]

/-- For pairwise distinct vertices `r`, `u`, and `v`, the cut value on `{u,v}` is the xor
of the two cut values on the edges from the root `r`. -/
lemma incidenceVector_apply_pair_eq_of_root_values {n : ℕ} (W : Finset (Fin n))
    {r u v : Fin n} (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v) :
    completeGraphCutIncidenceVector W ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩ =
      if completeGraphCutIncidenceVector W ⟨s(r, u), by simpa [Sym2.mk_isDiag_iff] using hru⟩ =
          completeGraphCutIncidenceVector W ⟨s(r, v), by simpa [Sym2.mk_isDiag_iff] using hrv⟩ then
        0
      else
        1 := by
  -- Evaluate all three cut indicators and split on the memberships of the three vertices in `W`.
  rw [completeGraphCutIncidenceVector_apply_pair W u v
      (by simpa [Sym2.mk_isDiag_iff] using huv)]
  rw [completeGraphCutIncidenceVector_apply_pair W r u
      (by simpa [Sym2.mk_isDiag_iff] using hru)]
  rw [completeGraphCutIncidenceVector_apply_pair W r v
      (by simpa [Sym2.mk_isDiag_iff] using hrv)]
  by_cases hr : r ∈ W <;> by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [hr, hu, hv]

/-- The edge joining the root vertex `0` to `u.succ` is nondegenerate.
-/
lemma rootEdge_not_diag {n : ℕ} (u : Fin n) :
    ¬ (s((0 : Fin (n + 1)), u.succ) : Sym2 (Fin (n + 1))).IsDiag := by
  -- The successor vertex cannot equal the root.
  simp [Sym2.mk_isDiag_iff, eq_comm, Fin.succ_ne_zero]

/-- The edge from the root `0` to `u.succ` in the complete graph on
`Fin (n + 1)`. -/
def rootEdge {n : ℕ} (u : Fin n) : complete_graph_edges (n + 1) :=
  ⟨s((0 : Fin (n + 1)), u.succ), by exact rootEdge_not_diag u⟩

/-- Distinct successor vertices determine a nondegenerate edge. -/
lemma succPairEdge_not_diag {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ¬ (s(u.succ, v.succ) : Sym2 (Fin (n + 1))).IsDiag := by
  -- Distinct predecessors stay distinct after applying `Fin.succ`.
  rw [Sym2.mk_isDiag_iff]
  intro hdiag
  apply huv
  apply Fin.ext
  exact Nat.succ.inj (congrArg Fin.val hdiag)

/-- The edge joining `u.succ` and `v.succ`. -/
def succPairEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) : complete_graph_edges (n + 1) :=
  ⟨s(u.succ, v.succ), by exact succPairEdge_not_diag huv⟩

/-- The edge `{u.succ,v.succ}` is the xor of the two root-edge values. -/
lemma incidenceVector_apply_succPair_eq_of_root_values {n : ℕ} (W : Finset (Fin (n + 1)))
    {u v : Fin n} (huv : u ≠ v) :
    completeGraphCutIncidenceVector W (succPairEdge u v huv) =
      if completeGraphCutIncidenceVector W (rootEdge u) = completeGraphCutIncidenceVector W (rootEdge v) then 0 else 1 := by
  -- Specialize the general root-edge xor formula to the distinguished root vertex `0`.
  exact incidenceVector_apply_pair_eq_of_root_values W
    (r := (0 : Fin (n + 1))) (u := u.succ) (v := v.succ)
    (Ne.symm (Fin.succ_ne_zero u))
    (Ne.symm (Fin.succ_ne_zero v))
    (fun h => huv (Fin.succ_injective _ h))

/-- Reversing the order of the endpoints of a root edge leaves its cut-incidence coordinate unchanged. -/
lemma incidenceVector_rootEdge_symm {n : ℕ} (W : Finset (Fin (n + 1))) (u : Fin n)
    (h : ¬ (s(u.succ, (0 : Fin (n + 1))) : Sym2 (Fin (n + 1))).IsDiag) :
    completeGraphCutIncidenceVector W ⟨s(u.succ, 0), h⟩ = completeGraphCutIncidenceVector W (rootEdge u) := by
  -- Reversing the edge endpoints does not change the cut-incidence coordinate.
  rw [completeGraphCutIncidenceVector_apply_pair W u.succ 0 h]
  rw [rootEdge, completeGraphCutIncidenceVector_apply_pair W 0 u.succ (rootEdge_not_diag u)]
  exact incidenceValue_symm W u.succ 0

/-- On `Fin (n + 1)`, a cut-incidence vector is determined by its values
on the edges adjacent to the root vertex `0`. -/
lemma incidenceVector_eq_of_root_values_eq {n : ℕ}
    (W U : Finset (Fin (n + 1)))
    (hroot : ∀ u : Fin n, completeGraphCutIncidenceVector W (rootEdge u) = completeGraphCutIncidenceVector U (rootEdge u)) :
    completeGraphCutIncidenceVector W = completeGraphCutIncidenceVector U := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨u, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨v, rfl⟩
        · -- The diagonal edge `{0,0}` is excluded from `complete_graph_edges`.
          exact False.elim <| he <| by simp [Sym2.mk_isDiag_iff]
        · -- The forward root-edge spelling matches the hypothesis directly.
          simpa [rootEdge] using hroot v
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨v, rfl⟩
        · -- The reverse root-edge spelling is normalized by the dedicated symmetry helper.
          rw [incidenceVector_rootEdge_symm W u he, incidenceVector_rootEdge_symm U u he]
          exact hroot u
        · by_cases huv : u = v
          · -- The diagonal successor-successor edge is excluded as well.
            subst huv
            exact False.elim <| he <| by simp [Sym2.mk_isDiag_iff]
          · -- Once normalized to `succPairEdge`, the root values determine the edge value.
            simpa [succPairEdge, hroot u, hroot v] using
              (show completeGraphCutIncidenceVector W (succPairEdge u v huv) =
                  completeGraphCutIncidenceVector U (succPairEdge u v huv) by
                rw [incidenceVector_apply_succPair_eq_of_root_values (W := W) huv]
                rw [incidenceVector_apply_succPair_eq_of_root_values (W := U) huv]
                simp [hroot u, hroot v])

/-- Every cut coordinate is either zero or one. -/
lemma incidenceVector_eq_zero_or_one {n : ℕ}
    (W : Finset (Fin n)) (e : complete_graph_edges n) :
    completeGraphCutIncidenceVector W e = 0 ∨ completeGraphCutIncidenceVector W e = 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      -- Concrete pair evaluation leaves only the endpoint-membership dichotomy.
      rw [completeGraphCutIncidenceVector_apply_pair W u v he]
      by_cases huv : (u ∈ W) = (v ∈ W) <;> simp [huv]

/-- The root edge `rootEdge u` is always incident to the distinguished
root vertex `0`. -/
lemma zero_mem_rootEdge
    {k : ℕ} (u : Fin (2 * k)) :
    (0 : Fin (2 * k + 1)) ∈
      ((rootEdge u : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) := by
  simp [rootEdge, Sym2.mem_iff]

/-- Among successor vertices, `rootEdge u` is incident exactly to
`u.succ`. -/
lemma succ_mem_rootEdge_iff
    {k : ℕ} (j u : Fin (2 * k)) :
    j.succ ∈ ((rootEdge u : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) ↔
      j = u := by
  simp [rootEdge, Sym2.mem_iff]

/-- No successor-pair edge is incident to the distinguished root vertex
`0`. -/
lemma zero_not_mem_succPairEdge
    {k : ℕ} (u q : Fin (2 * k)) (huq : u ≠ q) :
    (0 : Fin (2 * k + 1)) ∉
      ((succPairEdge u q huq : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) := by
  intro h
  rw [succPairEdge, Sym2.mem_iff] at h
  rcases h with h0 | h0
  · exact Fin.succ_ne_zero u h0.symm
  · exact Fin.succ_ne_zero q h0.symm

/-- Among successor vertices, `succPairEdge u q huq` is incident exactly
to `u.succ` and `q.succ`. -/
lemma succ_mem_succPairEdge_iff
    {k : ℕ} (j u q : Fin (2 * k)) (huq : u ≠ q) :
    j.succ ∈
      ((succPairEdge u q huq : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) ↔
        j = u ∨ j = q := by
  simp [succPairEdge, Sym2.mem_iff]

noncomputable section

/-- The boundary edge set `δ(S)` of a vertex subset `S` in the complete graph on `Fin n`. -/
abbrev edgeBoundary {n : ℕ} (S : Finset (Fin n)) : Finset (complete_graph_edges n) :=
  Finset.univ.filter
    fun e ↦ completeGraphEdge e ∈ SimpleGraph.cutEdgeFinset (completeGraph (Fin n)) (S : Set (Fin n))

/-- A complete-graph edge coordinate lies in the boundary exactly when its corresponding
graph edge belongs to the cut of the same shore. -/
theorem mem_edgeBoundary_iff_mem_cutEdgeFinset
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n) :
    e ∈ edgeBoundary S ↔ completeGraphEdge e ∈ SimpleGraph.cutEdgeFinset (completeGraph (Fin n)) (S : Set (Fin n)) := by
  simp [edgeBoundary]

/-- Membership in `δ(S)` means that the edge admits one endpoint in `S` and the other outside
`S`. -/
theorem mem_edgeBoundary_iff_mixed_endpoints
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n) :
    e ∈ edgeBoundary S ↔ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = e.1 := by
  simpa [completeGraphEdge] using
    (mem_cutEdgeFinset_iff (completeGraph (Fin n)) :
      completeGraphEdge e ∈ SimpleGraph.cutEdgeFinset (completeGraph (Fin n)) (S : Set (Fin n)) ↔
        ∃ u ∈ (S : Set (Fin n)), ∃ v ∉ (S : Set (Fin n)), s(u, v) = completeGraphEdge e)

/-- Membership in `δ(S)` is equivalent to saying that the two canonical `Sym2.out` endpoints of
`e` lie on opposite sides of the cut. -/
theorem mem_edgeBoundary_iff_out_endpoints
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n) :
    e ∈ edgeBoundary S ↔
      (e.1.out.1 ∈ S ∧ e.1.out.2 ∉ S) ∨ (e.1.out.2 ∈ S ∧ e.1.out.1 ∉ S) := by
  constructor
  · intro he
    rcases (mem_edgeBoundary_iff_mixed_endpoints S e).1 he with ⟨u, hu, v, hv, huv⟩
    rw [← e.1.out_eq] at huv
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact (mem_edgeBoundary_iff_mixed_endpoints S e).2
        ⟨e.1.out.1, h₁, e.1.out.2, h₂, e.1.out_eq⟩
    · exact (mem_edgeBoundary_iff_mixed_endpoints S e).2
        ⟨e.1.out.2, h₁, e.1.out.1, h₂, Sym2.eq_swap.trans e.1.out_eq⟩

/-- Membership in `δ(S)` means that the canonical cut-incidence vector of `S` takes value `1` on
that edge coordinate. -/
theorem mem_edgeBoundary_iff_cutValue_eq_one
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n) :
    e ∈ edgeBoundary S ↔ completeGraphCutIncidenceVector S e = 1 := by
  rw [mem_edgeBoundary_iff_out_endpoints]
  have hpair :
      completeGraphCutIncidenceVector S e =
        if (e.1.out.1 ∈ S) = (e.1.out.2 ∈ S) then 0 else 1 := by
    simpa [e.1.out_eq] using
      (completeGraphCutIncidenceVector_apply_pair S e.1.out.1 e.1.out.2 (by simpa [e.1.out_eq] using e.2))
  rw [hpair]
  by_cases h₁ : e.1.out.1 ∈ S
  · by_cases h₂ : e.1.out.2 ∈ S
    · have hsame :
          (e.1.out.1 ∈ S) = (e.1.out.2 ∈ S) := by
        exact propext (by simp [h₁, h₂])
      simp [h₁, h₂]
    · have hdiff :
          (e.1.out.1 ∈ S) ≠ (e.1.out.2 ∈ S) := by
        intro hsame
        exact h₂ (hsame ▸ h₁)
      simp [h₁, h₂]
  · by_cases h₂ : e.1.out.2 ∈ S
    · have hdiff :
          (e.1.out.1 ∈ S) ≠ (e.1.out.2 ∈ S) := by
        intro hsame
        exact h₁ (hsame ▸ h₂)
      simp [h₁, h₂]
    · have hsame :
          (e.1.out.1 ∈ S) = (e.1.out.2 ∈ S) := by
        exact propext (by simp [h₁, h₂])
      simp [h₁, h₂]

/-- The left-hand side `∑_{e ∈ δ(S)} x_e` of the subtour-elimination constraint associated with
`S`. -/
def subtourValue
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) : ℝ :=
  Finset.sum (edgeBoundary S) x

/-- Every coordinate of the canonical cut-incidence vector is either `0` or `1`. -/
theorem cutIncidenceVector_eq_zero_or_one
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n) :
    completeGraphCutIncidenceVector S e = 0 ∨ completeGraphCutIncidenceVector S e = 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      rw [completeGraphCutIncidenceVector_apply_pair S u v he]
      by_cases huv : (u ∈ S) = (v ∈ S) <;> simp [huv]

/-- The canonical cut-incidence vector is the indicator of the boundary-edge finset `δ(S)`. -/
theorem cutIncidenceVector_eq_indicator_edgeBoundary
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n) :
    completeGraphCutIncidenceVector S e = if e ∈ edgeBoundary S then 1 else 0 := by
  by_cases he : e ∈ edgeBoundary S
  · simpa [he] using (mem_edgeBoundary_iff_cutValue_eq_one S e).mp he
  · rcases cutIncidenceVector_eq_zero_or_one S e with hzero | hone
    · simp [he, hzero]
    · exfalso
      exact he ((mem_edgeBoundary_iff_cutValue_eq_one S e).2 hone)

/-- `subtourValue S x` is the sum of the coordinates of `x` over the cut `δ(S)`. -/
theorem subtourValue_eq_sum
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    subtourValue S x = Finset.sum (edgeBoundary S) x :=
  rfl

/-- The subtour-elimination sum is the canonical dot product with the cut-incidence
vector of `S`. -/
theorem subtourValue_eq_dotProduct
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    subtourValue S x = completeGraphCutIncidenceVector S ⬝ᵥ x := by
  symm
  calc
    completeGraphCutIncidenceVector S ⬝ᵥ x
        = ∑ e : complete_graph_edges n, (if e ∈ edgeBoundary S then 1 else 0) * x e := by
            simp [dotProduct, cutIncidenceVector_eq_indicator_edgeBoundary]
    _ = Finset.sum (edgeBoundary S) x := by
          calc
            ∑ e : complete_graph_edges n, (if e ∈ edgeBoundary S then 1 else 0) * x e
                = ∑ e : complete_graph_edges n, if e ∈ edgeBoundary S then x e else 0 := by
                    refine Finset.sum_congr rfl fun e _ ↦ ?_
                    by_cases he : e ∈ edgeBoundary S <;> simp [he]
            _ = Finset.sum (edgeBoundary S) x := by
                  have huniv :
                      Finset.univ.filter
                          (fun e : complete_graph_edges n ↦ e ∈ edgeBoundary S) = edgeBoundary S := by
                    ext e
                    simp
                  rw [← huniv, Finset.sum_filter]
                  simp
    _ = subtourValue S x := by
          rw [subtourValue]

/-- The induced complete-graph edges on `S`, recorded in the
`complete_graph_edges n` coordinates. -/
def inducedEdges {n : ℕ} (S : Finset (Fin n)) :
    Finset (complete_graph_edges n) :=
  Finset.univ.filter fun e ↦
    ((completeGraphEdge e : (completeGraph (Fin n)).edgeSet) : Sym2 (Fin n)) ∈
      ((⊤ : (completeGraph (Fin n)).Subgraph).induce (S : Set (Fin n))).edgeSet

/-- Membership in `inducedEdges S` means that both canonical
endpoints of `e` lie in `S`. -/
lemma mem_inducedEdges_iff
    {n : ℕ} (S : Finset (Fin n))
    (e : complete_graph_edges n) :
    e ∈ inducedEdges S ↔ e.1.out.1 ∈ S ∧ e.1.out.2 ∈ S := by
  have hneq : e.1.out.1 ≠ e.1.out.2 := by
    -- Complete-graph edge coordinates are non-diagonal unordered pairs.
    intro hout_eq
    apply e.2
    rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
    exact hout_eq
  rw [inducedEdges, Finset.mem_filter]
  constructor
  · intro he
    rw [completeGraphEdge_coe, ← e.1.out_eq, SimpleGraph.Subgraph.mem_edgeSet] at he
    simpa [SimpleGraph.Subgraph.induce, hneq] using he.2
  · intro he
    refine ⟨by simp, ?_⟩
    rw [completeGraphEdge_coe, ← e.1.out_eq, SimpleGraph.Subgraph.mem_edgeSet]
    simpa [SimpleGraph.Subgraph.induce, hneq] using he

/-- An induced edge of `S` cannot also lie in the boundary `δ(S)`. -/
lemma not_mem_edgeBoundary_of_mem_induced
    {n : ℕ} (S : Finset (Fin n))
    (e : complete_graph_edges n)
    (he : e ∈ inducedEdges S) :
    e ∉ edgeBoundary S := by
  -- The cut `δ(S)` requires exactly one endpoint in `S`, while an induced edge has both.
  rw [mem_inducedEdges_iff] at he
  intro hcut
  rcases (mem_edgeBoundary_iff_out_endpoints S e).1 hcut with
    (⟨_, h₂⟩ | ⟨_, h₁⟩)
  · exact h₂ he.2
  · exact h₁ he.1

end

end CompleteGraphCut
