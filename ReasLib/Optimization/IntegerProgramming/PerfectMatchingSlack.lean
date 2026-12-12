/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Finset.Functor
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.SubgraphIncidence
public import ReasLib.Optimization.IntegerProgramming.RectangleCover
public import ReasLib.Optimization.LinearProgramming

/-!
# Perfect matching slack matrix

The columns are perfect matchings of the complete graph on `n` vertices. The
rows record edge nonnegativity and odd-cut inequalities. An edge row records
whether the edge belongs to the matching, and an odd-cut row records the number
of matching edges crossing the cut minus one. Rectangles indexed by vertex
quadruples cover the nonzero entries, giving a rectangle covering number of
at most `n^4`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace SimpleGraph.PerfectMatchingSlack

/-- The perfect-matching subgraphs of the complete graph on `Fin n`. -/
abbrev Column (n : ℕ) :=
  {M : (SimpleGraph.completeGraph (Fin n)).Subgraph // M.IsPerfectMatching}

/-- The odd vertex sets of the complete graph on `Fin n` with size strictly between
`1` and `n - 1`. -/
abbrev OddCut (n : ℕ) :=
  {S : Set (Fin n) // Odd S.ncard ∧ 1 < S.ncard ∧ S.ncard < n - 1}

/-- The nonnegativity rows indexed by edges and the rows indexed by odd cuts. -/
abbrev Row (n : ℕ) :=
  (SimpleGraph.completeGraph (Fin n)).edgeSet ⊕ OddCut n

open scoped Classical in
private abbrev rowEquiv (n : ℕ) := Fintype.equivFin (Row n)

open scoped Classical in
private abbrev colEquiv (n : ℕ) := Fintype.equivFin (Column n)

private abbrev edgeEquiv (n : ℕ) := Fintype.equivFin ((SimpleGraph.completeGraph (Fin n)).edgeSet)

open scoped Classical in
private def perfectMatchingFacetMatrix (n : ℕ) :
    Matrix (Fin (Fintype.card (Row n)))
      (Fin (Fintype.card ((SimpleGraph.completeGraph (Fin n)).edgeSet))) ℝ :=
  fun i j ↦
    match (rowEquiv n).symm i with
    | .inl e => if (edgeEquiv n).symm j = e then -1 else 0
    | .inr S =>
        if (edgeEquiv n).symm j ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
          then -1 else 0

open scoped Classical in
private def perfectMatchingFacetBounds (n : ℕ) :
    Fin (Fintype.card (Row n)) → ℝ :=
  fun i ↦
    match (rowEquiv n).symm i with
    | .inl _ => 0
    | .inr _ => -1

open scoped Classical in
private def perfectMatchingFacetVertices (n : ℕ) :
    Fin (Fintype.card (Column n)) →
      Fin (Fintype.card ((SimpleGraph.completeGraph (Fin n)).edgeSet)) → ℝ :=
  fun j i ↦
    ((colEquiv n).symm j).1.edgeIncidenceVector ℝ ((edgeEquiv n).symm i)

open scoped Classical in
/-- The real slack matrix of the complete graph on `Fin n`, formed by `slack_matrix`
from its edge nonnegativity and odd-cut inequalities at the incidence vectors of its
perfect matchings. The rows, columns and edge coordinates are enumerated by `Fintype.equivFin`. -/
def matrix (n : ℕ) :
    Matrix (Fin (Fintype.card (Row n)))
      (Fin (Fintype.card (Column n))) ℝ :=
  slack_matrix (perfectMatchingFacetMatrix n) (perfectMatchingFacetBounds n)
    (perfectMatchingFacetVertices n)

open scoped Classical in
private def oddCutSlack {n : ℕ} (S : OddCut n) (M : Column n) : ℝ :=
  (((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).filter
    fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet).card : ℝ) - 1

open scoped Classical in
/-- The complete-graph perfect-matching slack matrix indexed directly by edges and odd cuts
on the rows and perfect matchings on the columns. -/
def nativeMatrix (n : ℕ) :
    Matrix (Row n) (Column n) ℝ
  | .inl e, M => if (e : Sym2 (Fin n)) ∈ M.1.edgeSet then 1 else 0
  | .inr S, M => oddCutSlack S M

open scoped Classical in
/-- An edge nonnegativity row has slack one exactly when the matching contains the edge. -/
@[simp] theorem nativeMatrix_inl_apply {n : ℕ}
    (e : (SimpleGraph.completeGraph (Fin n)).edgeSet) (M : Column n) :
    nativeMatrix n (.inl e) M = if (e : Sym2 (Fin n)) ∈ M.1.edgeSet then 1 else 0 := by
  rfl

open scoped Classical in
/-- An odd-cut row has slack equal to the number of matching edges crossing the cut minus one. -/
@[simp] theorem nativeMatrix_inr_apply {n : ℕ} (S : OddCut n) (M : Column n) :
    nativeMatrix n (.inr S) M =
      (((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).filter
        fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet).card : ℝ) - 1 := by
  rfl

open scoped Classical in
private lemma cutSum_eq_card {n : ℕ} (S : Set (Fin n)) (M : Column n) :
    (cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S).sum (M.1.edgeIncidenceVector ℝ) =
      (((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S).filter
        fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet).card : ℝ) := by
  let cut :
      Finset (SimpleGraph.completeGraph (Fin n)).edgeSet :=
    (cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S).filter
      fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet
  let edgeEmbedding : (SimpleGraph.completeGraph (Fin n)).edgeSet ↪ Sym2 (Fin n) :=
    ⟨fun e ↦ e, fun _ _ h ↦ Subtype.ext h⟩
  -- Rewrite the cut sum as a `0,1` indicator sum over the same cut-edge finset.
  calc
    (cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S).sum (M.1.edgeIncidenceVector ℝ) =
        (cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S).sum
          (fun e ↦ if (e : Sym2 (Fin n)) ∈ M.1.edgeSet then 1 else 0) := by
      simp [Subgraph.edgeIncidenceVector]
    -- A boolean indicator sum is exactly the cardinality of the filtered cut edges.
    _ = (cut.card : ℝ) := by
      rw [Finset.sum_boole (R := ℝ)
        (p := fun e : (SimpleGraph.completeGraph (Fin n)).edgeSet ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet)
        (s := (cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S))]
    -- Map the filtered cut through the canonical edge-to-`Sym2` embedding to match the
    -- normalized odd-cut slack presentation.
    _ = ((cut.map edgeEmbedding).card : ℝ) := by
      rw [Finset.card_map]
    _ = (((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S).filter
      fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet).card : ℝ) := by
      have hmap :
          cut.map edgeEmbedding =
            (do
              let a ← cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S
              pure (a : Sym2 (Fin n))).filter fun e ↦ e ∈ M.1.edgeSet := by
        ext e
        simp [cut, edgeEmbedding]
      simpa using congrArg (fun s : Finset (Sym2 (Fin n)) ↦ (s.card : ℝ)) hmap

open scoped Classical in
private lemma one_le_cutCard {n : ℕ} (S : OddCut n) (M : Column n) :
    1 ≤ ((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).filter
      fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet).card := by
  by_contra hlt
  have hcard_zero :
      ((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).filter
        fun e ↦ (e : Sym2 (Fin n)) ∈ M.1.edgeSet).card = 0 := by
    omega
  have hfilter_empty :
      ((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).filter
        fun e ↦ e.1 ∈ M.1.edgeSet) = ∅ := by
    simpa using Finset.card_eq_zero.mp hcard_zero
  have hno_cut :
      ∀ {e : (SimpleGraph.completeGraph (Fin n)).edgeSet},
        e.1 ∈ M.1.edgeSet →
          e ∉ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 := by
    intro e he hedge
    have hmem :
        e ∈
          ((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).filter
            fun e' ↦ e'.1 ∈ M.1.edgeSet) := by
      exact Finset.mem_filter.mpr ⟨hedge, he⟩
    simp [hfilter_empty] at hmem
  have hinduced_match : (M.1.induce S.1).IsMatching := by
    intro v hv
    obtain ⟨w, hvw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp M.2) v
    have hw_in : w ∈ S.1 := by
      by_contra hw_notin
      let e : (SimpleGraph.completeGraph (Fin n)).edgeSet := ⟨s(v, w), M.1.adj_sub hvw⟩
      have hedge : e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 := by
        rw [mem_cutEdgeFinsetOfFintypeEdges_iff]
        exact ⟨v, hv, w, hw_notin, rfl⟩
      exact hno_cut (show e.1 ∈ M.1.edgeSet by
          change s(v, w) ∈ M.1.edgeSet
          exact Subgraph.mem_edgeSet.2 hvw) hedge
    refine ⟨w, ?_, ?_⟩
    · exact ⟨hv, hw_in, hvw⟩
    · intro x hx
      exact huniq x hx.2.2
  have hEven : Even S.1.ncard := by
    have hParity := @Subgraph.IsMatching.even_card _ _ (M.1.induce S.1)
      (Fintype.ofFinite _) hinduced_match
    rwa [← Set.ncard_eq_toFinset_card', Subgraph.induce_verts] at hParity
  exact (Nat.not_even_iff_odd.mpr S.2.1) hEven

open scoped Classical in
private lemma reindexedSlackMatrix_nonnegativity_apply {n : ℕ}
    (e : (SimpleGraph.completeGraph (Fin n)).edgeSet) (M : Column n) :
    Matrix.reindex (rowEquiv n).symm (colEquiv n).symm
        (matrix n) (.inl e) M =
      if (e : Sym2 (Fin n)) ∈ M.1.edgeSet then 1 else 0 := by
  -- Expand the reindexed slack entry and collapse the dot product to the unique edge column.
  calc
    Matrix.reindex (rowEquiv n).symm (colEquiv n).symm
        (matrix n) (.inl e) M
      = 0 - (((perfectMatchingFacetMatrix n) *ᵥ
          (perfectMatchingFacetVertices n ((colEquiv n) M))) ((rowEquiv n) (.inl e))) := by
          simp [Matrix.reindex, matrix, slack_matrix,
            perfectMatchingFacetBounds]
    _ = if (e : Sym2 (Fin n)) ∈ M.1.edgeSet then 1 else 0 := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (edgeEquiv n e)]
          · by_cases hmem : (e : Sym2 (Fin n)) ∈ M.1.edgeSet
            · simp [perfectMatchingFacetMatrix, perfectMatchingFacetVertices,
                Subgraph.edgeIncidenceVector, hmem]
            · simp [perfectMatchingFacetMatrix, perfectMatchingFacetVertices,
                Subgraph.edgeIncidenceVector, hmem]
          · intro j hj
            have hneq : (edgeEquiv n).symm j ≠ e := by
              intro hje
              apply hj
              simpa using congrArg (edgeEquiv n) hje
            simp [perfectMatchingFacetMatrix, perfectMatchingFacetVertices, hneq]

open scoped Classical in
private lemma reindexedSlackMatrix_oddCut_apply {n : ℕ}
    (S : OddCut n) (M : Column n) :
    Matrix.reindex (rowEquiv n).symm (colEquiv n).symm
        (matrix n) (.inr S) M =
      oddCutSlack S M := by
  have hmul :
      ((perfectMatchingFacetMatrix n) *ᵥ (perfectMatchingFacetVertices n ((colEquiv n) M)))
          ((rowEquiv n) (.inr S)) =
        -((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).sum
          (M.1.edgeIncidenceVector ℝ)) := by
    -- Reindex the finite sum from `Fin` back to the complete-graph edge coordinates.
    calc
      ((perfectMatchingFacetMatrix n) *ᵥ (perfectMatchingFacetVertices n ((colEquiv n) M)))
          ((rowEquiv n) (.inr S))
        = ∑ j,
            (if (edgeEquiv n).symm j ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
              then (-1 : ℝ) else 0) *
              M.1.edgeIncidenceVector ℝ ((edgeEquiv n).symm j) := by
            simp [Matrix.mulVec, dotProduct, perfectMatchingFacetMatrix,
              perfectMatchingFacetVertices]
      _ =
          ∑ j,
            if (edgeEquiv n).symm j ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
              then -(M.1.edgeIncidenceVector ℝ ((edgeEquiv n).symm j))
            else 0 := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hmem : (edgeEquiv n).symm j
              ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
            · simp only [if_pos hmem, neg_one_mul]
            · simp only [if_neg hmem, zero_mul]
      _ = ∑ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
            if e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 then
              -(M.1.edgeIncidenceVector ℝ e)
            else 0 := by
            exact (Fintype.sum_equiv (edgeEquiv n)
              (fun e : (SimpleGraph.completeGraph (Fin n)).edgeSet ↦
                if e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 then
                  -(M.1.edgeIncidenceVector ℝ e)
                else 0)
              (fun j : Fin (Fintype.card ((SimpleGraph.completeGraph (Fin n)).edgeSet)) ↦
                if (edgeEquiv n).symm j ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
                  then -(M.1.edgeIncidenceVector ℝ ((edgeEquiv n).symm j))
                else 0)
              (fun e ↦ by simp [edgeEquiv])).symm
      _ = (cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).sum
            (fun e ↦ -(M.1.edgeIncidenceVector ℝ e)) := by
            simp [Finset.sum_ite_mem]
      _ = -((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).sum
        (M.1.edgeIncidenceVector ℝ)) := by
            rw [Finset.sum_neg_distrib]
  -- Rewrite the odd-cut slack through the cut-sum cardinality identity.
  calc
    Matrix.reindex (rowEquiv n).symm (colEquiv n).symm
        (matrix n) (.inr S) M
      = -1 - (((perfectMatchingFacetMatrix n) *ᵥ
          (perfectMatchingFacetVertices n ((colEquiv n) M))) ((rowEquiv n) (.inr S))) := by
          simp [Matrix.reindex, matrix, slack_matrix,
            perfectMatchingFacetBounds]
    _ =
        -1 - (-((cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1).sum
          (M.1.edgeIncidenceVector ℝ))) := by
          rw [hmul]
    _ = oddCutSlack S M := by
          rw [oddCutSlack, cutSum_eq_card]
          ring

open scoped Classical in
/-- The matrix indexed by edges, odd cuts and matchings is the reindexing of the
`Fin`-indexed slack matrix along the inverse row and column enumerations. -/
theorem nativeMatrix_eq_reindex (n : ℕ) :
    nativeMatrix n =
      Matrix.reindex (Fintype.equivFin (Row n)).symm (Fintype.equivFin (Column n)).symm
        (matrix n) := by
  -- Check the two row types separately and use the explicit row formulas above.
  ext row col
  cases row with
  | inl e =>
      exact (reindexedSlackMatrix_nonnegativity_apply e col).symm
  | inr S =>
      exact (reindexedSlackMatrix_oddCut_apply S col).symm

open scoped Classical in
private lemma exists_two_cut_edges_of_oddCutSlack_ne_zero {n : ℕ}
    (S : OddCut n) (M : Column n) (hslack : oddCutSlack S M ≠ 0) :
    ∃ e₁ e₂ : (SimpleGraph.completeGraph (Fin n)).edgeSet,
      e₁ ≠ e₂ ∧
        (e₁ : Sym2 (Fin n)) ∈ M.1.edgeSet ∧
        (e₂ : Sym2 (Fin n)) ∈ M.1.edgeSet ∧
        e₁ ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 ∧
        e₂ ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 := by
  let cut :
      Finset (Sym2 (Fin n)) :=
    (do
      let a ← cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
      pure (a : Sym2 (Fin n))).filter fun e ↦ e ∈ M.1.edgeSet
  have hcut_ge : 1 ≤ cut.card := by
    -- The odd-cut inequalities force at least one matching edge across every odd cut.
    simpa [cut] using one_le_cutCard S M
  have hcut_ne_one : cut.card ≠ 1 := by
    -- A nonzero slack means the filtered cut cardinality is not exactly `1`.
    intro hcard
    apply hslack
    have : (cut.card : ℝ) = 1 := by
      exact_mod_cast hcard
    have hzero : ((cut.card : ℝ) - 1) = 0 := by
      linarith
    simpa [oddCutSlack, cut] using hzero
  have hcut_gt : 1 < cut.card := lt_of_le_of_ne hcut_ge (Ne.symm hcut_ne_one)
  obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := Finset.one_lt_card.mp hcut_gt
  have hf₁' :
      f₁ ∈
          (do
            let a ← cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
            pure (a : Sym2 (Fin n))) ∧
        f₁ ∈ M.1.edgeSet := by
    simpa [cut] using hf₁
  have hf₂' :
      f₂ ∈
          (do
            let a ← cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
            pure (a : Sym2 (Fin n))) ∧
        f₂ ∈ M.1.edgeSet := by
    simpa [cut] using hf₂
  have hf₁'' :
      ∃ e₁ : (SimpleGraph.completeGraph (Fin n)).edgeSet,
        e₁ ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 ∧
          (e₁ : Sym2 (Fin n)) = f₁ := by
    simpa using hf₁'.1
  have hf₂'' :
      ∃ e₂ : (SimpleGraph.completeGraph (Fin n)).edgeSet,
        e₂ ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1 ∧
          (e₂ : Sym2 (Fin n)) = f₂ := by
    simpa using hf₂'.1
  rcases hf₁'' with ⟨e₁, he₁cut, rfl⟩
  rcases hf₂'' with ⟨e₂, he₂cut, he₂eq⟩
  have hne' : e₁ ≠ e₂ := by
    intro h
    apply hne
    simpa [he₂eq] using
      congrArg (fun e : (SimpleGraph.completeGraph (Fin n)).edgeSet ↦ (e : Sym2 (Fin n))) h
  exact ⟨e₁, e₂, hne', hf₁'.2, by simpa [he₂eq] using hf₂'.2, he₁cut, he₂cut⟩

open scoped Classical in
private lemma oddCutSlack_ne_zero_of_two_cut_edges {n : ℕ}
    (S : OddCut n) (M : Column n) {e₁ e₂ : (SimpleGraph.completeGraph (Fin n)).edgeSet}
    (hne : e₁ ≠ e₂) (he₁ : (e₁ : Sym2 (Fin n)) ∈ M.1.edgeSet)
    (he₂ : (e₂ : Sym2 (Fin n)) ∈ M.1.edgeSet)
    (hcut₁ : e₁ ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1)
    (hcut₂ : e₂ ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1) :
    oddCutSlack S M ≠ 0 := by
  let cut :
      Finset (Sym2 (Fin n)) :=
    (do
      let a ← cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1
      pure (a : Sym2 (Fin n))).filter fun e ↦ e ∈ M.1.edgeSet
  have hnotdiag₁ : ¬ (e₁ : Sym2 (Fin n)).IsDiag := by
    simpa [SimpleGraph.mem_edgeSet] using e₁.2
  have hnotdiag₂ : ¬ (e₂ : Sym2 (Fin n)).IsDiag := by
    simpa [SimpleGraph.mem_edgeSet] using e₂.2
  have he₁cut : (e₁ : Sym2 (Fin n)) ∈ cut := by
    simp [cut, hcut₁, he₁, hnotdiag₁]
  have he₂cut : (e₂ : Sym2 (Fin n)) ∈ cut := by
    simp [cut, hcut₂, he₂, hnotdiag₂]
  have hcut_gt : 1 < cut.card := by
    refine Finset.one_lt_card.mpr ?_
    refine ⟨(e₁ : Sym2 (Fin n)), he₁cut, (e₂ : Sym2 (Fin n)), he₂cut, ?_⟩
    intro h
    apply hne
    exact Subtype.ext h
  intro hzero
  have hcut_eq_one : cut.card = 1 := by
    have hzero' : ((cut.card : ℝ) - 1) = 0 := by
      simpa [oddCutSlack, cut] using hzero
    have : (cut.card : ℝ) = 1 := by
      linarith [hzero']
    exact_mod_cast this
  omega

private def quadrupleRectangleRowSet (n : ℕ) :
    Fin n × Fin n × Fin n × Fin n → Set (Row n)
  | (u, v, x, y) =>
      {row | match row with
        | .inl e => (e : Sym2 (Fin n)) = s(u, v) ∨ (e : Sym2 (Fin n)) = s(x, y)
        | .inr S =>
            s(u, v) ≠ s(x, y) ∧
              (∃ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
                (e : Sym2 (Fin n)) = s(u, v) ∧
                  e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1) ∧
              (∃ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
                (e : Sym2 (Fin n)) = s(x, y) ∧
                  e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1)}

private def quadrupleRectangleColSet (n : ℕ) :
    Fin n × Fin n × Fin n × Fin n → Set (Column n)
  | (u, v, x, y) => {M | s(u, v) ∈ M.1.edgeSet ∧ s(x, y) ∈ M.1.edgeSet}

open scoped Classical in
private lemma quadrupleRectangleEntry_ne_zero {n : ℕ} {q : Fin n × Fin n × Fin n × Fin n}
    {row : Row n} {col : Column n}
    (hrow : row ∈ quadrupleRectangleRowSet n q) (hcol : col ∈ quadrupleRectangleColSet n q) :
    nativeMatrix n row col ≠ 0 := by
  rcases q with ⟨u, v, x, y⟩
  have hcol' : s(u, v) ∈ col.1.edgeSet ∧ s(x, y) ∈ col.1.edgeSet := by
    simpa [quadrupleRectangleColSet] using hcol
  cases row with
  | inl e =>
      have hrow' : (e : Sym2 (Fin n)) = s(u, v) ∨ (e : Sym2 (Fin n)) = s(x, y) := by
        simpa [quadrupleRectangleRowSet] using hrow
      rcases hrow' with hrow_uv | hrow_xy
      · have hedge : (e : Sym2 (Fin n)) ∈ col.1.edgeSet := by
          simpa [hrow_uv] using hcol'.1
        simp [nativeMatrix, hedge]
      · have hedge : (e : Sym2 (Fin n)) ∈ col.1.edgeSet := by
          simpa [hrow_xy] using hcol'.2
        simp [nativeMatrix, hedge]
  | inr S =>
      have hrow' :
          s(u, v) ≠ s(x, y) ∧
            (∃ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
              (e : Sym2 (Fin n)) = s(u, v) ∧
                e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1) ∧
            (∃ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
              (e : Sym2 (Fin n)) = s(x, y) ∧
                e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1) := by
        simpa [quadrupleRectangleRowSet] using hrow
      rcases hrow' with ⟨hneq, ⟨e₁, he₁, hcut₁⟩, ⟨e₂, he₂, hcut₂⟩⟩
      have hne : e₁ ≠ e₂ := by
        intro h
        apply hneq
        simpa [he₁, he₂] using
          congrArg (fun e : (SimpleGraph.completeGraph (Fin n)).edgeSet ↦ (e : Sym2 (Fin n))) h
      have he₁M : (e₁ : Sym2 (Fin n)) ∈ col.1.edgeSet := by
        simpa [he₁] using hcol'.1
      have he₂M : (e₂ : Sym2 (Fin n)) ∈ col.1.edgeSet := by
        simpa [he₂] using hcol'.2
      simpa [nativeMatrix] using
        oddCutSlack_ne_zero_of_two_cut_edges S col hne he₁M he₂M hcut₁ hcut₂

open scoped Classical in
private lemma exists_quadrupleCover_of_positive_slack (n : ℕ) :
    ∀ row col, nativeMatrix n row col ≠ 0 →
      ∃ q, row ∈ quadrupleRectangleRowSet n q ∧ col ∈ quadrupleRectangleColSet n q := by
  intro row col hslack
  cases row with
  | inl e =>
      have hedge : (e : Sym2 (Fin n)) ∈ col.1.edgeSet := by
        by_contra hedge
        exact hslack (by simp [nativeMatrix, hedge])
      refine ⟨(e.1.out.1, e.1.out.2, e.1.out.1, e.1.out.2), ?_, ?_⟩
      · -- A nonnegativity row is covered by the rectangle indexed by the repeated edge quadruple.
        change (e : Sym2 (Fin n)) = s(e.1.out.1, e.1.out.2) ∨
            (e : Sym2 (Fin n)) = s(e.1.out.1, e.1.out.2)
        exact Or.inl e.1.out_eq.symm
      · -- Positive slack on a nonnegativity row means the corresponding edge lies in the matching.
        simpa [quadrupleRectangleColSet, e.1.out_eq] using And.intro hedge hedge
  | inr S =>
      obtain ⟨e₁, e₂, hne, he₁M, he₂M, hcut₁, hcut₂⟩ :=
        exists_two_cut_edges_of_oddCutSlack_ne_zero S col hslack
      have hsym_ne : s(e₁.1.out.1, e₁.1.out.2) ≠ s(e₂.1.out.1, e₂.1.out.2) := by
        intro hs
        apply hne
        apply Subtype.ext
        exact e₁.1.out_eq.symm.trans (hs.trans e₂.1.out_eq)
      refine ⟨(e₁.1.out.1, e₁.1.out.2, e₂.1.out.1, e₂.1.out.2), ?_, ?_⟩
      · -- The odd-cut row is covered by the rectangle indexed by the two cut edges from the hint.
        change s(e₁.1.out.1, e₁.1.out.2) ≠ s(e₂.1.out.1, e₂.1.out.2) ∧
            (∃ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
              (e : Sym2 (Fin n)) = s(e₁.1.out.1, e₁.1.out.2) ∧
                e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1) ∧
            (∃ e : (SimpleGraph.completeGraph (Fin n)).edgeSet,
              (e : Sym2 (Fin n)) = s(e₂.1.out.1, e₂.1.out.2) ∧
                e ∈ cutEdgeFinsetOfFintypeEdges (SimpleGraph.completeGraph (Fin n)) S.1)
        exact ⟨hsym_ne, ⟨e₁, e₁.1.out_eq.symm, hcut₁⟩, ⟨e₂, e₂.1.out_eq.symm, hcut₂⟩⟩
      · -- Both chosen cut edges belong to the matching, so the column lies in the same rectangle.
        simpa [quadrupleRectangleColSet, e₁.1.out_eq, e₂.1.out_eq] using And.intro he₁M he₂M

private abbrev activeQuadruple (n : ℕ) :=
  {q : Fin n × Fin n × Fin n × Fin n //
      (quadrupleRectangleRowSet n q).Nonempty ∧ (quadrupleRectangleColSet n q).Nonempty}

private def quadrupleRectangleMatrix (n : ℕ) (q : activeQuadruple n) :
    Matrix (Row n) (Column n) ℝ :=
  rectangle_indicator (quadrupleRectangleRowSet n q.1) (quadrupleRectangleColSet n q.1)

private lemma quadrupleRectangleMatrix_is_rectangleMatrix (n : ℕ) (q : activeQuadruple n) :
    is_rectangle_matrix (quadrupleRectangleMatrix n q) := by
  exact rectangle_indicator_is_rectangle_matrix q.2.1 q.2.2

open scoped Classical in
private lemma quadrupleRectangleCover (n : ℕ) :
    ∃ R : Fin (Fintype.card (activeQuadruple n)) →
      Matrix (Row n) (Column n) ℝ,
      is_rectangle_cover (nativeMatrix n) R := by
  let e : Fin (Fintype.card (activeQuadruple n)) ≃ activeQuadruple n :=
    (Fintype.equivFin (activeQuadruple n)).symm
  refine ⟨fun t ↦ quadrupleRectangleMatrix n (e t), ?_⟩
  refine (is_rectangle_cover_iff).mpr ?_
  refine ⟨fun t ↦ quadrupleRectangleMatrix_is_rectangleMatrix n (e t), ?_⟩
  ext p
  rcases p with ⟨row, col⟩
  constructor
  · intro hp
    obtain ⟨q, hrow, hcol⟩ :=
      exists_quadrupleCover_of_positive_slack n row col (mem_matrix_support_iff.mp hp)
    let aq : activeQuadruple n := ⟨q, ⟨⟨row, hrow⟩, ⟨col, hcol⟩⟩⟩
    refine Set.mem_iUnion.2 ⟨Fintype.equivFin (activeQuadruple n) aq, ?_⟩
    simpa only [e, Equiv.symm_apply_apply, quadrupleRectangleMatrix,
      mem_matrix_support_rectangle_indicator_iff] using And.intro hrow hcol
  · intro hp
    rcases Set.mem_iUnion.1 hp with ⟨t, ht⟩
    have hmem :
        row ∈ quadrupleRectangleRowSet n (e t).1 ∧
          col ∈ quadrupleRectangleColSet n (e t).1 := by
      simpa only [quadrupleRectangleMatrix, mem_matrix_support_rectangle_indicator_iff] using ht
    exact mem_matrix_support_iff.mpr (quadrupleRectangleEntry_ne_zero hmem.1 hmem.2)

open scoped Classical in
/-- The rectangle covering number of the complete-graph perfect-matching slack
matrix is at most `n ^ 4`. -/
theorem rectangleCoveringNumber_le (n : ℕ) :
    rectangle_covering_number (matrix n) ≤ n ^ 4 := by
  obtain ⟨R, hR⟩ := quadrupleRectangleCover n
  have hR' :
      is_rectangle_cover (matrix n)
        (fun t ↦ Matrix.reindex (rowEquiv n) (colEquiv n) (R t)) := by
    -- Transport the displayed cover back through the canonical row and column equivalences.
    simpa [nativeMatrix_eq_reindex] using
      hR.reindex (rowEquiv n) (colEquiv n)
  refine (rectangle_covering_number_le hR').trans ?_
  calc
    Fintype.card (activeQuadruple n) ≤
        Fintype.card (Fin n × Fin n × Fin n × Fin n) := by
          exact Fintype.card_subtype_le _
    _ = n ^ 4 := by
          calc
            Fintype.card (Fin n × Fin n × Fin n × Fin n) = n * (n * (n * n)) := by
              simp [Fintype.card_prod]
            _ = n ^ 4 := by
              simp [pow_succ, Nat.mul_assoc]

end SimpleGraph.PerfectMatchingSlack

end

end
