/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.EdgeCover
public import ReasLib.Combinatorics.SimpleGraph.IncidenceUnimodular
public import ReasLib.LinearAlgebra.Matrix.ColumnColoring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Edge colorings and edge cover packings of bipartite graphs

The edge incidence matrix of a bipartite graph is totally unimodular.
Equitable colorings of its columns balance the incident color counts at
each vertex. With as many colors as the maximum degree, each color class
is a matching. With as many colors as the minimum degree, each color
class covers every vertex in the positive-degree case.

It follows that the chromatic number of the line graph equals the maximum
degree. For a nonempty vertex set, the maximum number of pairwise
edge-disjoint edge covers equals the minimum degree.
-/

public section

noncomputable section

open scoped BigOperators

universe u

namespace SimpleGraph

variable {V : Type u}

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

open scoped Classical in
/-- Incident edges in `G.edgeSet` are counted by the degree. -/
private lemma incidentEdgeCard_eq_degree (v : V) :
    Fintype.card {e : G.edgeSet // v ∈ (e : Sym2 V)} = G.degree v := by
  let incidentEquiv : {e : G.edgeSet // v ∈ (e : Sym2 V)} ≃ G.incidenceSet v :=
    { toFun := fun e ↦ ⟨e.1, e.1.2, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := by
        intro e
        cases e
        rfl
      right_inv := by
        intro e
        cases e
        rfl }
  -- The incident-edge subtype is equivalent to the incidence-set subtype already used for
  -- `degree`.
  calc
    Fintype.card {e : G.edgeSet // v ∈ (e : Sym2 V)} = Fintype.card (G.incidenceSet v) :=
      Fintype.card_congr incidentEquiv
    _ = G.degree v := G.card_incidenceSet_eq_degree v

open scoped Classical in
/-- The universal finset of incident edges has cardinality `degree v`. -/
private lemma incidentEdgeFilterCard_eq_degree (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  -- Realize the filtered universal finset as the canonical fintype on the incident-edge subtype.
  calc
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card =
        Fintype.card {e : G.edgeSet // v ∈ (e : Sym2 V)} := by
          symm
          exact Fintype.card_ofFinset
            (p := {e : G.edgeSet | v ∈ (e : Sym2 V)})
            (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))
            (fun e ↦ by simp)
    _ = G.degree v := incidentEdgeCard_eq_degree G v

open scoped Classical in
/-- Reindexing the edge-incidence matrix along `Finite.equivFin`
transports the selected `Fin` entry back to the original edge-set entry. -/
private lemma reindexedEdgeIncMatrix_apply (v : V) (j : Fin (Nat.card G.edgeSet)) :
    (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
      (G.edgeIncMatrix ℤ)) ((Finite.equivFin V) v) j =
      G.edgeIncMatrix ℤ v ((Finite.equivFin G.edgeSet).symm j) := by
  -- Unfold the matrix reindexing once so the selected `Fin`-entry becomes the original
  -- edge-indexed incidence entry.
  rw [Matrix.reindex_apply]
  change G.edgeIncMatrix ℤ ((Finite.equivFin V).symm ((Finite.equivFin V) v))
    ((Finite.equivFin G.edgeSet).symm j) = _
  rw [Equiv.symm_apply_apply]

open scoped Classical in
/-- The reindexed edge-incidence entry is the `0/1` indicator that the
chosen vertex is an endpoint of the chosen edge. -/
private lemma reindexedEdgeIncMatrix_apply_eq_indicator (v : V) (j : Fin (Nat.card G.edgeSet)) :
    (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
      (G.edgeIncMatrix ℤ)) ((Finite.equivFin V) v) j =
      if v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) then 1 else 0 := by
  rw [reindexedEdgeIncMatrix_apply]
  -- Split on whether the chosen vertex is an endpoint of the chosen edge.
  by_cases h :
      v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V))
  · have hinc :
        (((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V) ∈ G.incidenceSet v := by
      simpa [SimpleGraph.edge_mem_incidenceSet_iff] using h
    rw [ite_eq_left h]
    simpa [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply] using
      G.incMatrix_of_mem_incidenceSet (R := ℤ) hinc
  · have hinc :
        (((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V) ∉ G.incidenceSet v := by
      simpa [SimpleGraph.edge_mem_incidenceSet_iff] using h
    rw [ite_eq_right h]
    simpa [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply] using
      G.incMatrix_of_notMem_incidenceSet (R := ℤ) hinc

open scoped Classical in
/-- The reindexed edge-incidence row sum at `v` equals `degree v`. -/
private lemma reindexedEdgeIncMatrix_rowSum_eq_degree (v : V) :
    (∑ j : Fin (Nat.card G.edgeSet),
        (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
          (G.edgeIncMatrix ℤ)) ((Finite.equivFin V) v) j) = G.degree v := by
  -- First rewrite the row as the sum of endpoint indicators over the reindexed edge columns.
  calc
    ∑ j : Fin (Nat.card G.edgeSet),
        (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
          (G.edgeIncMatrix ℤ)) ((Finite.equivFin V) v) j =
      ∑ j : Fin (Nat.card G.edgeSet),
        if v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          simpa using reindexedEdgeIncMatrix_apply_eq_indicator (G := G) v j
    -- Reindex the finite sum back from `Fin` to the actual edge-set type.
    _ = ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then (1 : ℤ) else 0 := by
          symm
          exact Fintype.sum_equiv (Finite.equivFin G.edgeSet)
            (fun e : G.edgeSet ↦ if v ∈ (e : Sym2 V) then (1 : ℤ) else 0)
            (fun j : Fin (Nat.card G.edgeSet) ↦
              if v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) then
                (1 : ℤ)
              else
                0)
            (fun e ↦ by
              have he : (Finite.equivFin G.edgeSet).symm ((Finite.equivFin G.edgeSet) e) = e :=
                by simpa using Equiv.symm_apply_apply (Finite.equivFin G.edgeSet) e
              have hsym2 :
                  ((((Finite.equivFin G.edgeSet).symm ((Finite.equivFin G.edgeSet) e) : G.edgeSet) :
                    Sym2 V)) = (e : Sym2 V) := by
                simpa using congrArg (fun x : G.edgeSet ↦ (x : Sym2 V)) he
              change (if v ∈ (e : Sym2 V) then (1 : ℤ) else 0) =
                if v ∈ ((((Finite.equivFin G.edgeSet).symm ((Finite.equivFin G.edgeSet) e) :
                  G.edgeSet) : Sym2 V)) then (1 : ℤ) else 0
              rw [hsym2])
    -- A sum of `0/1` indicators is exactly the cardinality of the filtered edge set.
    _ = ((Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card : ℤ) := by
          simpa using
            (Finset.sum_boole (R := ℤ)
              (p := fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))
              (s := Finset.univ))
    _ = G.degree v := by
          exact congrArg (fun n : ℕ ↦ (n : ℤ)) (incidentEdgeFilterCard_eq_degree (G := G) v)

open scoped Classical in
/-- For the reindexed edge-incidence matrix, a row/color sum is exactly
the number of incident edges carrying that color. -/
private lemma columnColorSum_edgeIncMatrix_eq_incidentColorCount
    {k : ℕ} (κ : Fin (Nat.card G.edgeSet) → Fin k) (c : Fin k) (v : V) :
    Matrix.columnColorSum
        (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
          (G.edgeIncMatrix ℤ))
        κ c ((Finite.equivFin V) v) =
      ((Finset.univ.filter fun e : G.edgeSet ↦
          v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c).card : ℤ) := by
  unfold Matrix.columnColorSum
  rw [Finset.sum_filter]
  -- Rewrite the row entries to the endpoint-indicator form before regrouping by actual edges.
  calc
    (∑ j : Fin (Nat.card G.edgeSet),
        if κ j = c then
          (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
            (G.edgeIncMatrix ℤ)) ((Finite.equivFin V) v) j
        else
          (0 : ℤ)) =
      (∑ j : Fin (Nat.card G.edgeSet),
        if κ j = c then
          (if v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) then (1 : ℤ) else 0)
        else
          (0 : ℤ)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hjc : κ j = c
            · simp [hjc]
              simpa using reindexedEdgeIncMatrix_apply_eq_indicator (G := G) v j
            · simp [hjc]
    -- Combine the color test and endpoint test into one indicator.
    _ =
      (∑ j : Fin (Nat.card G.edgeSet),
        if v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) ∧ κ j = c then
          (1 : ℤ)
        else
          (0 : ℤ)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hjc : κ j = c <;>
              by_cases hv :
                v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) <;>
                simp [hjc, hv, and_assoc, and_left_comm, and_comm]
    -- Reindex the filtered sum from `Fin` back to the actual edge set.
    _ =
      (∑ e : G.edgeSet,
        if v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c then (1 : ℤ) else 0) := by
          symm
          exact Fintype.sum_equiv (Finite.equivFin G.edgeSet)
            (fun e : G.edgeSet ↦
              if v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c then (1 : ℤ) else 0)
            (fun j : Fin (Nat.card G.edgeSet) ↦
              if v ∈ ((((Finite.equivFin G.edgeSet).symm j : G.edgeSet) : Sym2 V)) ∧ κ j = c then
                (1 : ℤ)
              else
                0)
            (fun e ↦ by
              have he : (Finite.equivFin G.edgeSet).symm ((Finite.equivFin G.edgeSet) e) = e :=
                by simpa using Equiv.symm_apply_apply (Finite.equivFin G.edgeSet) e
              have hsym2 :
                  ((((Finite.equivFin G.edgeSet).symm ((Finite.equivFin G.edgeSet) e) : G.edgeSet) :
                    Sym2 V)) = (e : Sym2 V) := by
                simpa using congrArg (fun x : G.edgeSet ↦ (x : Sym2 V)) he
              change
                (if v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c then (1 : ℤ) else 0) =
                  if
                      v ∈ ((((Finite.equivFin G.edgeSet).symm ((Finite.equivFin G.edgeSet) e) :
                        G.edgeSet) : Sym2 V)) ∧
                        κ ((Finite.equivFin G.edgeSet) e) = c then
                    (1 : ℤ)
                  else
                    0
              rw [hsym2])
    -- The remaining `0/1` sum is the desired filtered cardinality.
    _ = ((Finset.univ.filter fun e : G.edgeSet ↦
        v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c).card : ℤ) := by
          simpa using
            (Finset.sum_boole (R := ℤ)
              (p := fun e : G.edgeSet ↦
                v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c)
              (s := Finset.univ))

/-- The sum of `1`s over all colors other than `c` is `k - 1`. -/
private lemma sum_ones_erase_fin
    {k : ℕ} (hk : 0 < k) (c : Fin k) :
    Finset.sum (Finset.univ.erase c) (fun _ : Fin k ↦ (1 : ℤ)) = (k : ℤ) - 1 := by
  -- Normalize the erased tail by its cardinality and the fact that `Fin k` has exactly `k`
  -- elements.
  calc
    Finset.sum (Finset.univ.erase c) (fun _ : Fin k ↦ (1 : ℤ)) =
        ((Finset.univ.erase c).card : ℤ) := by
      simp
    _ = (k : ℤ) - 1 := by
      have hcard : (Finset.univ.erase c).card = k - 1 := by
        simpa [Finset.card_univ, hk.ne'] using
          Finset.card_erase_of_mem (s := (Finset.univ : Finset (Fin k))) (by simp : c ∈ Finset.univ)
      rw [hcard]
      have hk' : (1 : ℤ) ≤ k := by
        exact_mod_cast hk
      omega

/-- Balanced nonnegative counts with total sum at least the number of
colors must all be at least `1`. -/
private lemma one_le_of_balancedCounts_of_card_le_sum
    {k : ℕ} (hk : 0 < k) {a : Fin k → ℤ}
    (hnonneg : ∀ c, 0 ≤ a c)
    (hbal : ∀ c d, Int.natAbs (a c - a d) ≤ 1)
    (hsum : (k : ℤ) ≤ ∑ c, a c) :
    ∀ c, 1 ≤ a c := by
  intro c
  by_contra hc
  -- If one color vanishes, balance forces every other count to be at most `1`.
  have hc0 : a c = 0 := by
    have hle : a c ≤ 0 := by
      linarith
    linarith [hnonneg c, hle]
  have hall : ∀ d : Fin k, a d ≤ 1 := by
    intro d
    by_cases hdc : d = c
    · simpa [hdc, hc0]
    · have habs : |a d - a c| ≤ 1 := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hbal d c
      rcases Int.abs_le_one_iff.mp habs with hdiff | hdiff | hdiff <;> linarith [hnonneg d, hc0]
  have hrest :
      Finset.sum (Finset.univ.erase c) a ≤
        Finset.sum (Finset.univ.erase c) (fun _ : Fin k ↦ (1 : ℤ)) := by
    exact Finset.sum_le_sum fun d hd ↦ hall d
  have hsplit : (∑ d : Fin k, a d) = a c + Finset.sum (Finset.univ.erase c) a := by
    simpa [add_comm] using
      (Finset.sum_erase_add (s := Finset.univ) (a := c) (f := a) (by simp)).symm
  have hsmall : ∑ d : Fin k, a d ≤ (k : ℤ) - 1 := by
    rw [hsplit, hc0, zero_add]
    calc
      Finset.sum (Finset.univ.erase c) a ≤
          Finset.sum (Finset.univ.erase c) (fun _ : Fin k ↦ (1 : ℤ)) := hrest
      _ = (k : ℤ) - 1 := sum_ones_erase_fin hk c
  have hcontr : (k : ℤ) ≤ (k : ℤ) - 1 := le_trans hsum hsmall
  linarith

/-- If the maximum degree is zero, then the graph has no edges. -/
private lemma edgeSet_isEmpty_of_maxDegree_eq_zero (hΔ : G.maxDegree = 0) : IsEmpty G.edgeSet := by
  refine ⟨fun e ↦ ?_⟩
  rcases e with ⟨e, he⟩
  -- Unpack the edge to one endpoint; that endpoint would have positive degree, contradicting
  -- `maxDegree = 0`.
  induction e using Sym2.inductionOn with
  | hf v w =>
      have hadj : G.Adj v w := (G.mem_edgeSet).1 he
      have hpos : 0 < G.degree v := hadj.degree_pos_left
      have hbound : G.degree v ≤ 0 := by
        simpa [hΔ] using G.degree_le_maxDegree v
      exact (Nat.not_lt_of_ge hbound) hpos

/-- An equitable coloring already satisfies the row-balance bound for
all color pairs, with the diagonal case trivial. -/
private lemma equitableBalance_all_pairs
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (κ : Fin n → Fin k) (hκ : Matrix.IsEquitableColumnColoring A κ) :
    ∀ c d : Fin k, ∀ i : Fin m,
      Int.natAbs (Matrix.columnColorSum A κ c i - Matrix.columnColorSum A κ d i) ≤ 1 := by
  intro c d i
  -- The source hypothesis only omits the diagonal case, which reduces to `0`.
  by_cases hcd : c = d
  · subst hcd
    simp
  · exact hκ c d hcd i

open scoped Classical in
/-- An equitable coloring of the reindexed edge-incidence matrix yields
an edge labeling whose color classes are matchings when every degree is at most the
number of colors. -/
lemma isProperEdgeLabeling_of_equitableIncidenceColoring
    {k : ℕ} (hk : 0 < k) (κ : Fin (Nat.card G.edgeSet) → Fin k)
    (hκ : Matrix.IsEquitableColumnColoring
      (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
        (G.edgeIncMatrix ℤ)) κ)
    (hdeg : ∀ v : V, G.degree v ≤ k) :
    EdgeLabeling.IsProper (G := G) (fun e ↦ κ ((Finite.equivFin G.edgeSet) e)) := by
  let A : Matrix (Fin (Nat.card V)) (Fin (Nat.card G.edgeSet)) ℤ :=
    Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)
  intro c
  intro v hv
  change ∃ w, (EdgeLabeling.labelSubgraph (G := G) (fun e ↦ κ ((Finite.equivFin G.edgeSet) e)) c).Adj v w at hv
  rcases hv with ⟨w₀, hw₀⟩
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw
  let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦
    v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c
  let a : Fin k → ℤ := fun d ↦ Matrix.columnColorSum A κ d ((Finite.equivFin V) v)
  -- The equitable row-balance plus the degree bound forces each incident color count to be at
  -- most `1`.
  have hcard_le_one : (S.card : ℤ) ≤ 1 := by
    have hsum : ∑ d, a d ≤ k := by
      calc
        ∑ d, a d = ∑ d : Fin k, Matrix.columnColorSum A κ d ((Finite.equivFin V) v) := by
          rfl
        _ = ∑ j : Fin (Nat.card G.edgeSet), A ((Finite.equivFin V) v) j := by
          simpa using Matrix.sum_columnColorSum_eq_rowSum A κ ((Finite.equivFin V) v)
        _ = G.degree v := by
          dsimp [A]
          exact reindexedEdgeIncMatrix_rowSum_eq_degree (G := G) v
        _ ≤ k := by
          exact_mod_cast hdeg v
    have hc_le_one : a c ≤ 1 :=
      balanced_color_sums_le_rhs_of_total_bound hk (s := a) (B := 1)
        (fun d d' hne ↦ hκ d d' hne ((Finite.equivFin V) v))
        (by simpa only [mul_one] using hsum) c
    have hcount :
        a c =
          ((Finset.univ.filter fun e : G.edgeSet ↦
              v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c).card : ℤ) := by
      exact columnColorSum_edgeIncMatrix_eq_incidentColorCount G κ c v
    rw [hcount] at hc_le_one
    simpa [S] using hc_le_one
  have hcard_le_one_nat : S.card ≤ 1 := by
    exact_mod_cast hcard_le_one
  have huniq : ∀ {e e' : G.edgeSet}, e ∈ S → e' ∈ S → e = e' :=
    Finset.card_le_one_iff.mp hcard_le_one_nat
  let labeling : G.EdgeLabeling (Fin k) := fun e ↦ κ ((Finite.equivFin G.edgeSet) e)
  rcases (EdgeLabeling.labelSubgraph_adj_iff labeling).mp hw₀ with ⟨hadj₀, hcolor₀⟩
  rcases (EdgeLabeling.labelSubgraph_adj_iff labeling).mp hw with ⟨hadj, hcolor⟩
  let e₀ : G.edgeSet := ⟨s(v, w₀), (G.mem_edgeSet).2 hadj₀⟩
  let e : G.edgeSet := ⟨s(v, w), (G.mem_edgeSet).2 hadj⟩
  have hmem₀ : e₀ ∈ S := by
    dsimp [S]
    rw [Finset.mem_filter]
    refine ⟨by simp, ?_⟩
    constructor
    · simp [e₀, hadj₀.ne]
    · simpa [e₀, labeling] using hcolor₀
  have hmem : e ∈ S := by
    dsimp [S]
    rw [Finset.mem_filter]
    refine ⟨by simp, ?_⟩
    constructor
    · simp [e, hadj.ne]
    · simpa [e, labeling] using hcolor
  have hedge : e₀ = e := huniq hmem₀ hmem
  -- Equality of the two incident edges identifies the opposite endpoints.
  have hsym2 : s(v, w₀) = s(v, w) := by
    simpa [e₀, e] using congrArg (fun x : G.edgeSet ↦ (x : Sym2 V)) hedge
  exact
    (Sym2.congr_right.mp hsym2).symm

open scoped Classical in
/-- An equitable coloring of the reindexed edge-incidence matrix yields
an edge cover in each fixed color class, provided every degree is at least the number of colors. -/
lemma isEdgeCover_labelSubgraph_of_equitableIncidenceColoring
    {k : ℕ} (hk : 0 < k) (κ : Fin (Nat.card G.edgeSet) → Fin k)
    (hκ : Matrix.IsEquitableColumnColoring
      (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
        (G.edgeIncMatrix ℤ)) κ)
    (hdeg : ∀ v : V, k ≤ G.degree v) (c : Fin k) :
    (EdgeLabeling.labelSubgraph (G := G) (fun e ↦ κ ((Finite.equivFin G.edgeSet) e)) c).IsEdgeCover := by
  let A : Matrix (Fin (Nat.card V)) (Fin (Nat.card G.edgeSet)) ℤ :=
    Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)
  rw [Subgraph.IsEdgeCover]
  ext v
  constructor
  · intro hv
    simp
  · intro _
    rw [Subgraph.mem_support]
    let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦
      v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c
    let a : Fin k → ℤ := fun d ↦ Matrix.columnColorSum A κ d ((Finite.equivFin V) v)
    -- The same balanced-count argument, now with the lower degree bound, forces the chosen color
    -- to appear at least once at the fixed vertex.
    have hone_le_card : (1 : ℤ) ≤ S.card := by
      have hnonneg : ∀ d, 0 ≤ a d := by
        intro d
        have hcount :
            a d =
              ((Finset.univ.filter fun e : G.edgeSet ↦
                  v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = d).card : ℤ) := by
          exact columnColorSum_edgeIncMatrix_eq_incidentColorCount G κ d v
        rw [hcount]
        exact_mod_cast Nat.zero_le
          ((Finset.univ.filter fun e : G.edgeSet ↦
            v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = d).card)
      have hbal : ∀ d d' : Fin k, Int.natAbs (a d - a d') ≤ 1 := by
        intro d d'
        simpa [a, A] using equitableBalance_all_pairs A κ hκ d d' ((Finite.equivFin V) v)
      have hsum : (k : ℤ) ≤ ∑ d, a d := by
        calc
          (k : ℤ) ≤ G.degree v := by
            exact_mod_cast hdeg v
          _ = ∑ j : Fin (Nat.card G.edgeSet), A ((Finite.equivFin V) v) j := by
            dsimp [A]
            exact (reindexedEdgeIncMatrix_rowSum_eq_degree (G := G) v).symm
          _ = ∑ d : Fin k, Matrix.columnColorSum A κ d ((Finite.equivFin V) v) := by
            symm
            simpa using Matrix.sum_columnColorSum_eq_rowSum A κ ((Finite.equivFin V) v)
          _ = ∑ d, a d := by
            rfl
      have hc_ge_one : 1 ≤ a c :=
        one_le_of_balancedCounts_of_card_le_sum
          (hk := hk) hnonneg hbal hsum c
      have hcount :
          a c =
            ((Finset.univ.filter fun e : G.edgeSet ↦
                v ∈ (e : Sym2 V) ∧ κ ((Finite.equivFin G.edgeSet) e) = c).card : ℤ) := by
        exact columnColorSum_edgeIncMatrix_eq_incidentColorCount G κ c v
      rw [hcount] at hc_ge_one
      simpa [S] using hc_ge_one
    have hone_le_card_nat : 1 ≤ S.card := by
      exact_mod_cast hone_le_card
    rcases Finset.card_pos.mp (Nat.succ_le_iff.mp hone_le_card_nat) with ⟨e, heS⟩
    rcases Finset.mem_filter.mp heS with ⟨-, hmem, hcolor⟩
    let w : V := Sym2.Mem.other hmem
    have he_symm : (e : Sym2 V) = s(v, w) := by
      simp [w]
    have hadj : G.Adj v w := by
      have hEdge : s(v, w) ∈ G.edgeSet := by
        rw [← he_symm]
        exact e.2
      exact (G.mem_edgeSet).1 hEdge
    let e' : G.edgeSet := ⟨s(v, w), (G.mem_edgeSet).2 hadj⟩
    have hedge : e' = e := by
      apply Subtype.ext
      exact he_symm.symm
    have hcolor' : κ ((Finite.equivFin G.edgeSet) e') = c := by
      simpa [e', hedge] using hcolor
    -- Use the chosen incident edge to witness that `v` lies in the support of the fixed color
    -- class.
    refine ⟨w, ?_⟩
    let labeling : G.EdgeLabeling (Fin k) := fun e ↦ κ ((Finite.equivFin G.edgeSet) e)
    exact (EdgeLabeling.labelSubgraph_adj_iff labeling).mpr ⟨hadj, hcolor'⟩

/-- A finite bipartite graph has a proper edge labeling with a palette of
`G.maxDegree` colors. -/
lemma IsBipartite.exists_isProperEdgeLabeling
    (hG : G.IsBipartite) :
    ∃ C : G.EdgeLabeling (Fin G.maxDegree), EdgeLabeling.IsProper (G := G) C := by
  classical
  by_cases hΔ : G.maxDegree = 0
  · have hEdgeEmpty : IsEmpty G.edgeSet := edgeSet_isEmpty_of_maxDegree_eq_zero (G := G) hΔ
    refine ⟨fun e ↦ False.elim (hEdgeEmpty.false e), ?_⟩
    intro c
    -- In the zero-degree branch there are no colors and no edges, so matchingness is vacuous.
    rw [hΔ] at c
    exact Fin.elim0 c
  · let A : Matrix (Fin (Nat.card V)) (Fin (Nat.card G.edgeSet)) ℤ :=
      Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)
    have hk : 0 < G.maxDegree := Nat.pos_of_ne_zero hΔ
    have hTU0 : (G.edgeIncMatrix ℤ).IsTotallyUnimodular :=
      (SimpleGraph.edgeIncMatrix_isTotallyUnimodular_iff_isBipartite (G := G)).2 hG
    have hTU : A.IsTotallyUnimodular := by
      -- Reindex the TU incidence matrix to the `Fin`-indexed form of the coloring theorem.
      simpa only [A] using hTU0.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
    obtain ⟨κ, hκ⟩ := Matrix.existsEquitableColumnColoring A hTU hk
    refine ⟨fun e ↦ κ ((Finite.equivFin G.edgeSet) e), ?_⟩
    -- The equitable row counts force each fixed color class to contain at most one incident edge
    -- at every vertex, hence each class is a matching.
    exact isProperEdgeLabeling_of_equitableIncidenceColoring (G := G) hk κ hκ
      (fun v ↦ G.degree_le_maxDegree v)

/-- A finite bipartite graph on a nonempty vertex type has a packing of
`G.minDegree` pairwise edge-disjoint edge covers. -/
lemma IsBipartite.exists_edgeCoverPacking_card_eq_minDegree
    [Nonempty V] (hG : G.IsBipartite) :
    ∃ F : Finset G.Subgraph, IsEdgeCoverPacking G F ∧ F.card = G.minDegree := by
  classical
  by_cases hδ : G.minDegree = 0
  · refine ⟨∅, ?_, ?_⟩
    · -- The empty family is a valid packing when the target cardinality is zero.
      simp [IsEdgeCoverPacking]
    · simp [hδ]
  · let A : Matrix (Fin (Nat.card V)) (Fin (Nat.card G.edgeSet)) ℤ :=
      Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)
    have hk : 0 < G.minDegree := Nat.pos_of_ne_zero hδ
    have hTU0 : (G.edgeIncMatrix ℤ).IsTotallyUnimodular :=
      (SimpleGraph.edgeIncMatrix_isTotallyUnimodular_iff_isBipartite (G := G)).2 hG
    have hTU : A.IsTotallyUnimodular := by
      -- The same TU witness is reused, now with `k = G.minDegree`.
      simpa only [A] using hTU0.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
    obtain ⟨κ, hκ⟩ := Matrix.existsEquitableColumnColoring A hTU hk
    let C : G.EdgeLabeling (Fin G.minDegree) := fun e ↦ κ ((Finite.equivFin G.edgeSet) e)
    have hcover : ∀ c : Fin G.minDegree, (C.labelSubgraph c).IsEdgeCover := by
      intro c
      -- The lower degree bound forces every color to appear at least once at each vertex.
      simpa [C] using
        isEdgeCover_labelSubgraph_of_equitableIncidenceColoring
          (G := G) hk κ hκ (fun v ↦ G.minDegree_le_degree v) c
    obtain ⟨hpacking, hCard⟩ := C.isEdgeCoverPacking_image hcover
    refine ⟨_, hpacking, ?_⟩
    -- Package the color classes as the desired family of pairwise disjoint edge covers.
    simpa [C] using hCard

/-- If a finite simple graph `G` is bipartite, then the chromatic number of its line graph, i.e. the
edge-chromatic number of `G`, equals its maximum degree. -/
theorem IsBipartite.chromaticNumber_lineGraph_eq_maxDegree
    (hG : G.IsBipartite) :
    G.lineGraph.chromaticNumber = G.maxDegree := by
  obtain ⟨C, hC⟩ := hG.exists_isProperEdgeLabeling G
  refine le_antisymm ?_ ?_
  · -- The constructed proper edge-labeling gives a coloring of the line graph.
    rw [chromaticNumber_le_iff_colorable]
    exact (lineGraph_colorable_iff G).2 ⟨C, hC⟩
  · -- Every coloring of the line graph gives a proper edge-labeling using at least `Δ(G)` colors.
    refine (le_chromaticNumber_iff_colorable).2 ?_
    intro m hm
    rcases (lineGraph_colorable_iff G).1 hm with ⟨C', hC'⟩
    simpa using C'.maxDegree_le_card_of_isProper hC'

/-- In a finite bipartite graph on a nonempty vertex type, the maximum number of
pairwise edge-disjoint edge covers equals the minimum degree. -/
theorem IsBipartite.edgeCoverPackingNumber_eq_minDegree
    [Nonempty V] (hG : G.IsBipartite) :
    edgeCoverPackingNumber G = G.minDegree := by
  classical
  obtain ⟨F, hF, hCard⟩ :=
    hG.exists_edgeCoverPacking_card_eq_minDegree G
  rw [edgeCoverPackingNumber]
  have hNonempty :
      ({k : ℕ | ∃ F : Finset G.Subgraph, IsEdgeCoverPacking G F ∧ F.card = k}).Nonempty := by
    exact ⟨G.minDegree, ⟨F, hF, hCard⟩⟩
  have hBdd :
      BddAbove {k : ℕ | ∃ F : Finset G.Subgraph, IsEdgeCoverPacking G F ∧ F.card = k} := by
    refine ⟨G.minDegree, ?_⟩
    intro k hk
    rcases hk with ⟨F', hF', hCard'⟩
    rw [← hCard']
    exact hF'.card_le_minDegree F'
  refine le_antisymm ?_ ?_
  · -- Any admissible packing is bounded above by the minimum degree.
    exact csSup_le hNonempty fun k hk ↦ by
      rcases hk with ⟨F', hF', hCard'⟩
      rw [← hCard']
      exact hF'.card_le_minDegree F'
  · -- The constructed packing witnesses the lower bound for the supremum.
    exact le_csSup hBdd ⟨F, hF, hCard⟩

end SimpleGraph
