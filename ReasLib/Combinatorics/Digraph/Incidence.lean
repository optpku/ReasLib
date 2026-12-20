/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.Digraph.ArcSupport
public import ReasLib.LinearAlgebra.Matrix.DirectedIncidence
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incidence matrices of digraphs

The rational incidence matrix has one column per arc. Each column is the head
indicator minus the tail indicator, so a loop has a zero column. When adjacency
is asymmetric, the columns indexed by a finite set of arcs are linearly
independent exactly when the set contains no undirected cycle.

The kernel of the transpose consists of vertex functions that are constant on
each connected component of the underlying undirected graph. On a finite vertex
set the component indicators form a basis of this kernel, and the incidence
rank is the number of vertices minus the number of components.
-/

open scoped BigOperators Matrix

public section

namespace Digraph

variable {V : Type} (D : Digraph V)

/-- The oriented incidence matrix of a digraph over `ℚ`, with one column for each arc. Its
entries are the head indicator minus the tail indicator, so a loop has a zero column. -/
noncomputable abbrev incidenceMatrix : Matrix V D.Arc ℚ :=
  let tail : D.Arc → V := fun e ↦ e.tail
  let head : D.Arc → V := fun e ↦ e.head
  let M : Matrix V D.Arc ℚ := digraph_incidence_matrix ℚ tail head
  M

/-- If a vanishing relation among the restricted incidence columns is
supported at the row `v` by exactly one non-loop arc `e`, then the coefficient of `e` is zero. -/
lemma incidence_coefficient_eq_zero_of_leaf
    {F : Finset D.Arc} {c : ↥F → ℚ} {e : D.Arc} (heF : e ∈ F) {v : V}
    (hincident : e.tail = v ∨ e.head = v) (hne : e.tail ≠ e.head)
    (hunique :
      ∀ a : D.Arc, a ∈ F → a ≠ e → a.tail ≠ v ∧ a.head ≠ v)
    (hrel :
      ∑ a : ↥F, c a • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc)) = 0) :
    c ⟨e, heF⟩ = 0 := by
  classical
  have hv :
      ∑ a : ↥F, c a * D.incidenceMatrix v (a : D.Arc) = 0 := by
    -- Evaluating the column relation at the leaf row turns it into a scalar equation.
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hrel v
  have hsum_single :
      ∑ a : ↥F, c a * D.incidenceMatrix v (a : D.Arc) =
        c ⟨e, heF⟩ * D.incidenceMatrix v e := by
    refine Finset.sum_eq_single (a := (⟨e, heF⟩ : ↥F)) ?_ ?_
    · intro a _ hane
      have hane' : (a : D.Arc) ≠ e := by
        intro hae
        apply hane
        exact Subtype.ext hae
      have htail : (a : D.Arc).tail ≠ v := (hunique (a : D.Arc) a.2 hane').1
      have hhead : (a : D.Arc).head ≠ v := (hunique (a : D.Arc) a.2 hane').2
      have hzero : D.incidenceMatrix v (a : D.Arc) = 0 := by
        simpa [Digraph.incidenceMatrix] using
          (digraph_incidence_matrix_eq_zero_of_ne_endpoints
            ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) (w := v) (e := (a : D.Arc))
            htail.symm hhead.symm)
      simp [hzero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum_single] at hv
  rcases hincident with htail | hhead
  · -- At the tail row, the lone surviving incidence entry is `-1`.
    have hentry : D.incidenceMatrix v e = -1 := by
      simpa [Digraph.incidenceMatrix, htail] using
        (digraph_incidence_matrix_tail
          ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) e hne)
    rw [hentry] at hv
    linarith
  · -- At the head row, the lone surviving incidence entry is `1`.
    have hentry : D.incidenceMatrix v e = 1 := by
      simpa [Digraph.incidenceMatrix, hhead] using
        (digraph_incidence_matrix_head
          ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) e hne)
    rw [hentry] at hv
    linarith

/-- Adding a single coefficient at `e` adds exactly the corresponding
incidence column to the restricted linear combination. -/
private lemma add_single_coefficient_sum
    [DecidableEq V] {F : Finset D.Arc} (σ : ↥F → ℚ) (e : ↥F) (r : ℚ) :
    (∑ a : ↥F, (σ a + if a = e then r else 0) •
        (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) =
      (∑ a : ↥F, σ a • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) +
        r • (fun w : V ↦ D.incidenceMatrix w (e : D.Arc)) := by
  -- Rewrite each updated coefficient as an old term plus a singleton contribution.
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib]
  simp

/-- Traversing a support edge contributes the endpoint-delta vector,
with sign determined by whether the stored arc orientation agrees with the traversal. -/
lemma signed_incidence_column_eq_endpoint_delta
    [DecidableEq V]
    {e : D.Arc} {u v : V} (hne : u ≠ v)
    (hends : (e.tail = u ∧ e.head = v) ∨ (e.tail = v ∧ e.head = u)) :
    let sign : ℚ := if e.tail = u ∧ e.head = v then 1 else -1
    sign • (fun w : V ↦ D.incidenceMatrix w e) =
      fun w : V ↦ (if w = v then (1 : ℚ) else 0) - (if w = u then 1 else 0) :=
  by
    classical
    rcases hends with hforward | hreverse
    · -- In the forward orientation, the column is already the endpoint-delta vector.
      have htail_ne_head : e.tail ≠ e.head := by
        simpa [hforward.1, hforward.2] using hne
      have hsign : (if e.tail = u ∧ e.head = v then (1 : ℚ) else -1) = 1 := by
        simp [hforward]
      ext w
      by_cases hwv : w = v
      · have hentry : D.incidenceMatrix w e = 1 := by
          have hw_head : w = e.head := by
            simpa [hforward.2] using hwv
          simpa [hw_head, Digraph.incidenceMatrix] using
            (digraph_incidence_matrix_head
              ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) e htail_ne_head)
        rw [Pi.smul_apply, hsign, hentry]
        have hvu : v ≠ u := hne.symm
        simp [hwv, hvu]
      · by_cases hwu : w = u
        · have hentry : D.incidenceMatrix w e = -1 := by
            have hw_tail : w = e.tail := by
              simpa [hforward.1] using hwu
            simpa [hw_tail, Digraph.incidenceMatrix] using
              (digraph_incidence_matrix_tail
                ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) e htail_ne_head)
          rw [Pi.smul_apply, hsign, hentry]
          have huv : u ≠ v := hne
          simp [hwu, huv]
        · have hzero : D.incidenceMatrix w e = 0 := by
            have hw_tail : w ≠ e.tail := by simpa [hforward.1] using hwu
            have hw_head : w ≠ e.head := by simpa [hforward.2] using hwv
            simpa [Digraph.incidenceMatrix] using
              (digraph_incidence_matrix_eq_zero_of_ne_endpoints
                ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) hw_tail hw_head)
          rw [Pi.smul_apply, hsign, hzero]
          simp [hwv, hwu]
    · -- Route correction: when the traversal opposes the stored orientation, multiply by `-1`.
      have htail_ne_head : e.tail ≠ e.head := by
        simpa [hreverse.1, hreverse.2] using hne.symm
      have hnot_forward : ¬ (e.tail = u ∧ e.head = v) := by
        intro hforward
        exact hne (hforward.1.symm.trans hreverse.1)
      have hsign : (if e.tail = u ∧ e.head = v then (1 : ℚ) else -1) = -1 := by
        simp [hnot_forward]
      ext w
      by_cases hwv : w = v
      · have hentry : D.incidenceMatrix w e = -1 := by
          have hw_tail : w = e.tail := by
            simpa [hreverse.1] using hwv
          simpa [hw_tail, Digraph.incidenceMatrix] using
            (digraph_incidence_matrix_tail
              ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) e htail_ne_head)
        rw [Pi.smul_apply, hsign, hentry]
        have hvu : v ≠ u := hne.symm
        simp [hwv, hvu]
      · by_cases hwu : w = u
        · have hentry : D.incidenceMatrix w e = 1 := by
            have hw_head : w = e.head := by
              simpa [hreverse.2] using hwu
            simpa [hw_head, Digraph.incidenceMatrix] using
              (digraph_incidence_matrix_head
                ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) e htail_ne_head)
          rw [Pi.smul_apply, hsign, hentry]
          have huv : u ≠ v := hne
          simp [hwu, huv]
        · have hzero : D.incidenceMatrix w e = 0 := by
            have hw_tail : w ≠ e.tail := by simpa [hreverse.1] using hwv
            have hw_head : w ≠ e.head := by simpa [hreverse.2] using hwu
            simpa [Digraph.incidenceMatrix] using
              (digraph_incidence_matrix_eq_zero_of_ne_endpoints
                ℚ (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) hw_tail hw_head)
          rw [Pi.smul_apply, hsign, hzero]
          simp [hwv, hwu]

/-- A walk in the support graph yields a signed restricted incidence
relation that telescopes to the difference of the endpoint delta vectors, and any nonzero
coefficient comes from an undirected edge traversed by the walk. -/
lemma support_walk_incidence_telescopes
    [DecidableEq V] (hasymm : Std.Asymm D.Adj) {F : Finset D.Arc} {u v : V}
    (p : (D.supportGraph F).Walk u v) :
    ∃ σ : ↥F → ℚ,
      ((∑ a : ↥F, σ a • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) =
        (fun w : V ↦ (if w = v then (1 : ℚ) else 0) - (if w = u then 1 else 0))) ∧
      (∀ a : ↥F, σ a ≠ 0 → s((a : D.Arc).tail, (a : D.Arc).head) ∈ p.edges) := by
  classical
  -- Route correction: the previous statement tried to force a nonzero coefficient on the first
  -- edge for every nonempty walk, but backtracking walks such as `u-x-u` make that impossible.
  -- The source-faithful telescoping relation is true for arbitrary walks, and the nontriviality
  -- witness is recovered later only for cycles, where the first edge does not reappear.
  induction p with
  | nil =>
      refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · -- The empty walk telescopes to the zero endpoint-delta relation.
        ext w
        simp
      · intro a hσ
        exact False.elim (hσ rfl)
  | @cons u x v h p ih =>
      rcases ih with ⟨σ, hσsum, hσsupp⟩
      rcases (D.supportGraph_adj_iff_existsUnique_arc hasymm).1 h with
        ⟨hux_ne, ⟨e, ⟨heF, hends⟩, _⟩⟩
      let eF : ↥F := ⟨e, heF⟩
      let sign : ℚ := if e.tail = u ∧ e.head = x then 1 else -1
      have hedge :
          s(((eF : D.Arc).tail), ((eF : D.Arc).head)) = s(u, x) := by
        rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
        · simp [eF, htail, hhead]
        · simp [eF, htail, hhead]
      have hcol :
          sign • (fun w : V ↦ D.incidenceMatrix w (eF : D.Arc)) =
            (fun w : V ↦ (if w = x then (1 : ℚ) else 0) - (if w = u then 1 else 0)) := by
        simpa [sign, eF] using
          (D.signed_incidence_column_eq_endpoint_delta (e := e) (u := u) (v := x) hux_ne hends)
      have hdelta :
          (fun w : V ↦
            ((if w = v then (1 : ℚ) else 0) - (if w = x then 1 else 0)) +
              ((if w = x then (1 : ℚ) else 0) - (if w = u then 1 else 0))) =
            (fun w : V ↦ (if w = v then (1 : ℚ) else 0) - (if w = u then 1 else 0)) := by
        ext w
        ring
      refine ⟨fun a ↦ σ a + if a = eF then sign else 0, ?_, ?_⟩
      · -- Add the new support edge column to the suffix relation and let the endpoint deltas telescope.
        calc
          (∑ a : ↥F,
              (σ a + if a = eF then sign else 0) •
                (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) =
              (∑ a : ↥F, σ a • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) +
                sign • (fun w : V ↦ D.incidenceMatrix w (eF : D.Arc)) := by
                  simpa [eF, sign] using D.add_single_coefficient_sum σ eF sign
          _ =
              (fun w : V ↦ (if w = v then (1 : ℚ) else 0) - (if w = x then 1 else 0)) +
                (fun w : V ↦ (if w = x then (1 : ℚ) else 0) - (if w = u then 1 else 0)) := by
                  rw [hσsum, hcol]
          _ = (fun w : V ↦ (if w = v then (1 : ℚ) else 0) - (if w = u then 1 else 0)) := hdelta
      · intro a hσa
        by_cases hae : a = eF
        · -- The freshly added coefficient is supported on the new head edge.
          subst hae
          simp [SimpleGraph.Walk.edges_cons, hedge]
        · -- Any other nonzero coefficient already comes from the suffix walk.
          have hσa_old : σ a ≠ 0 := by
            intro hzero
            apply hσa
            simp [hae, hzero]
          have hmem : s((a : D.Arc).tail, (a : D.Arc).head) ∈ p.edges := hσsupp a hσa_old
          simp [SimpleGraph.Walk.edges_cons, hmem]

/-- An undirected cycle in the support graph gives a nontrivial linear
dependence among the restricted incidence columns. -/
lemma incidence_columns_not_linearIndependent_of_hasUndirectedCycle
    (hasymm : Std.Asymm D.Adj) {F : Finset D.Arc} (hcycle : D.HasUndirectedCycle F) :
    ¬ LinearIndependent ℚ
      (fun e : ↥F ↦ fun v : V ↦ D.incidenceMatrix v (e : D.Arc)) :=
by
  classical
  rcases hcycle with ⟨u, p, hpcycle⟩
  rcases SimpleGraph.Walk.not_nil_iff.mp hpcycle.not_nil with ⟨x, hux, q, hpcons⟩
  have hpcycle' : (SimpleGraph.Walk.cons hux q).IsCycle := by
    simpa [hpcons] using hpcycle
  have hqinfo := (SimpleGraph.Walk.cons_isCycle_iff q hux).1 hpcycle'
  rcases hqinfo with ⟨_, hfirst_not_mem⟩
  rcases (D.supportGraph_adj_iff_existsUnique_arc hasymm).1 hux with
    ⟨hux_ne, ⟨e, ⟨heF, hends⟩, _⟩⟩
  let eF : ↥F := ⟨e, heF⟩
  let sign : ℚ := if e.tail = u ∧ e.head = x then 1 else -1
  rcases D.support_walk_incidence_telescopes hasymm q with ⟨σ, hσsum, hσsupp⟩
  have hedge :
      s(((eF : D.Arc).tail), ((eF : D.Arc).head)) = s(u, x) := by
    rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
    · simp [eF, htail, hhead]
    · simp [eF, htail, hhead]
  have hσe_zero : σ eF = 0 := by
    by_contra hσe
    have hmem : s(((eF : D.Arc).tail), ((eF : D.Arc).head)) ∈ q.edges := hσsupp eF hσe
    exact hfirst_not_mem (hedge ▸ hmem)
  have hcol :
      sign • (fun w : V ↦ D.incidenceMatrix w (eF : D.Arc)) =
        (fun w : V ↦ (if w = x then (1 : ℚ) else 0) - (if w = u then 1 else 0)) := by
    simpa [sign, eF] using
      (D.signed_incidence_column_eq_endpoint_delta (e := e) (u := u) (v := x) hux_ne hends)
  have hzero :
      (fun w : V ↦
        ((if w = u then (1 : ℚ) else 0) - (if w = x then 1 else 0)) +
          ((if w = x then (1 : ℚ) else 0) - (if w = u then 1 else 0))) = 0 := by
    ext w
    simp
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨fun a ↦ σ a + if a = eF then sign else 0, ?_, ?_⟩
  · -- The suffix gives `δ_u - δ_x`; adding the first edge contributes `δ_x - δ_u`.
    calc
      (∑ a : ↥F,
          (σ a + if a = eF then sign else 0) •
            (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) =
          (∑ a : ↥F, σ a • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc))) +
            sign • (fun w : V ↦ D.incidenceMatrix w (eF : D.Arc)) := by
              simpa [eF, sign] using D.add_single_coefficient_sum σ eF sign
      _ =
          (fun w : V ↦ (if w = u then (1 : ℚ) else 0) - (if w = x then 1 else 0)) +
            (fun w : V ↦ (if w = x then (1 : ℚ) else 0) - (if w = u then 1 else 0)) := by
              rw [hσsum, hcol]
      _ = 0 := hzero
  · -- The first traversed support edge carries a nonzero coefficient, so the relation is nontrivial.
    refine ⟨eF, ?_⟩
    by_cases hforward : e.tail = u ∧ e.head = x
    · simp [eF, sign, hσe_zero, hforward]
    · simp [eF, sign, hσe_zero, hforward]

/-- Removing the zero coefficients from a vanishing incidence relation
does not change the resulting sum. -/
private lemma restrict_zero_relation_to_nonzeroSupport
    {F : Finset D.Arc} (σ : D.Arc → ℚ)
    (hrel :
      ∑ a : ↥F, σ (a : D.Arc) • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc)) = 0) :
    let S := F.filter fun e ↦ σ e ≠ 0
    ∑ a : ↥S, σ (a : D.Arc) • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc)) = 0 := by
  classical
  let column (a : D.Arc) : V → ℚ :=
    σ a • (fun w : V ↦ D.incidenceMatrix w a)
  have hF : ∑ a ∈ F, column a = 0 :=
    (Finset.sum_subtype F (fun _ ↦ Iff.rfl) column).trans hrel
  dsimp only
  rw [← Finset.sum_subtype _ (fun _ ↦ Iff.rfl) column, Finset.sum_filter]
  calc
    (∑ a ∈ F, if σ a ≠ 0 then column a else 0) = ∑ a ∈ F, column a := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : σ a = 0 <;> simp [ha, column]
    _ = 0 := hF

/-- For a finite set of arcs `F`, the columns of the incidence matrix indexed
by `F` are linearly independent if and only if `F` contains no cycle in the underlying undirected
graph. The asymmetry assumption formalizes the requirement that opposite orientations of
the same undirected edge are not both present as arcs. -/
theorem incidenceMatrix_columns_linearIndependent_iff_no_cycle
    (hasymm : Std.Asymm D.Adj) (F : Finset D.Arc) :
    LinearIndependent ℚ
      (fun e : ↥F ↦ fun v : V ↦ D.incidenceMatrix v (e : D.Arc)) ↔
      ¬ D.HasUndirectedCycle F := by
  classical
  constructor
  · intro hli hcycle
    -- A cycle gives a signed telescoping relation, so linear independence rules cycles out.
    exact D.incidence_columns_not_linearIndependent_of_hasUndirectedCycle hasymm hcycle hli
  · intro hnoCycle
    -- Rewrite "no undirected cycle" as support-graph acyclicity, then eliminate any nonzero
    -- coefficient by restricting to its nonzero support and using a leaf row of that forest.
    rw [Fintype.linearIndependent_iff]
    intro c hrel i
    let σ : D.Arc → ℚ := fun e ↦ if heF : e ∈ F then c ⟨e, heF⟩ else 0
    let S : Finset D.Arc := F.filter fun e ↦ σ e ≠ 0
    have hacycF : (D.supportGraph F).IsAcyclic := by
      rw [D.hasUndirectedCycle_iff_not_isAcyclic] at hnoCycle
      exact not_not.mp hnoCycle
    have hrelS :
        ∑ a : ↥S, σ (a : D.Arc) • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc)) = 0 := by
      -- The original relation is unchanged after removing all zero coefficients.
      have hrelσ :
          ∑ a : ↥F, σ (a : D.Arc) • (fun w : V ↦ D.incidenceMatrix w (a : D.Arc)) = 0 := by
        simpa [σ] using hrel
      simpa [S] using D.restrict_zero_relation_to_nonzeroSupport (F := F) σ hrelσ
    have hSF : S ⊆ F := by
      intro e heS
      exact (Finset.mem_filter.1 heS).1
    have hSempty : S = ∅ := by
      by_contra hS_ne
      have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_ne
      have hacycS : (D.supportGraph S).IsAcyclic := by
        exact hacycF.anti (D.supportGraph_mono (F := S) (G := F) hSF)
      rcases D.exists_leaf_arc_of_supportGraph_isAcyclic hasymm hacycS hSnonempty with
        ⟨e, heS, v, hincident, hne, hunique⟩
      have hσe_zero : σ e = 0 := by
        -- At a leaf vertex only one nonzero-support arc contributes, so its coefficient vanishes.
        exact D.incidence_coefficient_eq_zero_of_leaf
          (F := S) (c := fun a : ↥S ↦ σ (a : D.Arc)) heS hincident hne hunique hrelS
      exact (Finset.mem_filter.1 heS).2 hσe_zero
    have hi_not_mem : i.1 ∉ S := by
      simp [hSempty]
    by_cases hσi : σ i.1 = 0
    · simpa [σ, i.2] using hσi
    · exact False.elim (hi_not_mem (by simp [S, hσi]))

/-- Evaluating `((D.incidenceMatrix)ᵀ *ᵥ x)` on an arc subtracts the
tail value from the head value. -/
lemma incidenceMatrix_transpose_mulVec_apply [Fintype V] (x : V → ℚ) (e : D.Arc) :
    Matrix.mulVec (Matrix.transpose D.incidenceMatrix) x e = x e.head - x e.tail := by
  classical
  have hentry (w : V) : D.incidenceMatrix w e =
      (if w = e.head then (1 : ℚ) else 0) - (if w = e.tail then 1 else 0) := by
    by_cases hloop : e.tail = e.head
    · rw [hloop, sub_self]
      by_cases hw : w = e.head
      · subst w
        have hsum : ∑ a : V, D.incidenceMatrix a e = D.incidenceMatrix e.head e := by
          refine Finset.sum_eq_single e.head (fun a _ ha ↦ ?_) (by simp)
          exact digraph_incidence_matrix_eq_zero_of_ne_endpoints
            ℚ (Arc.tail D) (Arc.head D) (by simpa [hloop] using ha) ha
        exact hsum.symm.trans
          (sum_digraph_incidence_matrix_column ℚ (Arc.tail D) (Arc.head D) e)
      · exact digraph_incidence_matrix_eq_zero_of_ne_endpoints
          ℚ (Arc.tail D) (Arc.head D) (by simpa [hloop] using hw) hw
    · by_cases hhead : w = e.head
      · subst w
        have hne : e.head ≠ e.tail := fun h ↦ hloop h.symm
        simpa [hne] using
          digraph_incidence_matrix_head ℚ (Arc.tail D) (Arc.head D) e hloop
      · by_cases htail : w = e.tail
        · subst w
          simpa [hloop] using
            digraph_incidence_matrix_tail ℚ (Arc.tail D) (Arc.head D) e hloop
        · simpa [hhead, htail] using
            digraph_incidence_matrix_eq_zero_of_ne_endpoints
              ℚ (Arc.tail D) (Arc.head D) htail hhead
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, hentry, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib]
  simp

/-- The transpose-incidence kernel consists exactly of the vertex
functions that are constant on connected components of `D.toSimpleGraphInclusive`. -/
lemma incidenceMatrix_transpose_mulVec_eq_zero_iff_forall_reachable
    [Fintype V] {x : V → ℚ} :
    Matrix.mulVec (Matrix.transpose D.incidenceMatrix) x = 0 ↔
      ∀ i j : V, D.toSimpleGraphInclusive.Reachable i j → x i = x j := by
  classical
  constructor
  · intro hx i j hij
    have hconst_adj :
        ∀ ⦃u v : V⦄, D.toSimpleGraphInclusive.Adj u v → x u = x v := by
      intro u v huv
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with huv | hvu
      · let e : D.Arc := ⟨(u, v), huv⟩
        have he : Matrix.mulVec (Matrix.transpose D.incidenceMatrix) x e = 0 := by
          exact congrFun hx e
        rw [D.incidenceMatrix_transpose_mulVec_apply x e] at he
        linarith
      · let e : D.Arc := ⟨(v, u), hvu⟩
        have he : Matrix.mulVec (Matrix.transpose D.incidenceMatrix) x e = 0 := by
          exact congrFun hx e
        rw [D.incidenceMatrix_transpose_mulVec_apply x e] at he
        linarith
    rcases hij with ⟨p⟩
    -- Walk induction propagates equality across every undirected support edge.
    induction p with
    | nil =>
        rfl
    | @cons a b c hab p ih =>
        exact (hconst_adj hab).trans ih
  · intro hx
    ext e
    by_cases hloop : e.tail = e.head
    · rw [D.incidenceMatrix_transpose_mulVec_apply x e]
      simp [hloop]
    · have hadj : D.toSimpleGraphInclusive.Adj e.tail e.head := by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨hloop, Or.inl e.2⟩
      have heq : x e.tail = x e.head := hx e.tail e.head hadj.reachable
      rw [D.incidenceMatrix_transpose_mulVec_apply x e]
      simpa [sub_eq_zero] using heq.symm

/-- The indicator of a connected component lies in the kernel of the
transpose incidence map. -/
lemma mem_ker_toLin'_incidenceMatrix_transpose_of_connectedComponent [Fintype V] [DecidableEq V]
    [DecidableEq D.toSimpleGraphInclusive.ConnectedComponent]
    (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    (fun i ↦ if D.toSimpleGraphInclusive.connectedComponentMk i = c then 1 else 0) ∈
      LinearMap.ker (Matrix.toLin' (Matrix.transpose D.incidenceMatrix)) := by
  -- Rewrite kernel membership into the connected-component constancy criterion.
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  rw [D.incidenceMatrix_transpose_mulVec_eq_zero_iff_forall_reachable]
  intro i j hij
  have hcc :
      D.toSimpleGraphInclusive.connectedComponentMk i =
        D.toSimpleGraphInclusive.connectedComponentMk j :=
    SimpleGraph.ConnectedComponent.sound hij
  by_cases hi : D.toSimpleGraphInclusive.connectedComponentMk i = c
  · have hj : D.toSimpleGraphInclusive.connectedComponentMk j = c := by
      calc
        D.toSimpleGraphInclusive.connectedComponentMk j
          = D.toSimpleGraphInclusive.connectedComponentMk i := hcc.symm
        _ = c := hi
    simp [hi, hj]
  · have hj : D.toSimpleGraphInclusive.connectedComponentMk j ≠ c := by
      intro hj
      exact hi (hcc.trans hj)
    simp [hi, hj]

/-- The element of the transpose-incidence kernel that is `1` on component `c` and
`0` elsewhere. -/
@[expose] def incidenceMatrix_transpose_ker_componentIndicator [Fintype V] [DecidableEq V]
    [DecidableEq D.toSimpleGraphInclusive.ConnectedComponent]
    (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    LinearMap.ker (Matrix.toLin' (Matrix.transpose D.incidenceMatrix)) :=
  ⟨fun i ↦ if D.toSimpleGraphInclusive.connectedComponentMk i = c then (1 : ℚ) else 0,
    D.mem_ker_toLin'_incidenceMatrix_transpose_of_connectedComponent c⟩

/-- The connected-component indicator family in the transpose kernel is
linearly independent. -/
private lemma linearIndependent_incidenceMatrix_transpose_ker_componentIndicator [Fintype V] [DecidableEq V]
    [DecidableEq D.toSimpleGraphInclusive.ConnectedComponent] :
    LinearIndependent ℚ (D.incidenceMatrix_transpose_ker_componentIndicator) := by
  classical
  let _ : Fintype D.toSimpleGraphInclusive.ConnectedComponent := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro g hg c₀
  rw [Subtype.ext_iff] at hg
  have hEval :
      (∑ c : D.toSimpleGraphInclusive.ConnectedComponent,
          g c *
            (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c then (1 : ℚ) else 0)) = 0 := by
    simpa [incidenceMatrix_transpose_ker_componentIndicator] using congrFun hg c₀.out
  -- Evaluate at the representative of `c₀` to isolate the `c₀`-coefficient.
  have hsingle' :
      (∑ c : D.toSimpleGraphInclusive.ConnectedComponent,
          g c *
            (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c then (1 : ℚ) else 0)) =
        g c₀ *
          (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c₀ then (1 : ℚ) else 0) := by
    refine Finset.sum_eq_single c₀ ?_ ?_
    · intro c _ hcc
      have hout_not_mem : c₀.out ∉ c.supp := by
        intro hmem
        exact hcc (SimpleGraph.ConnectedComponent.eq_of_common_vertex hmem c₀.out_eq)
      have hneq : D.toSimpleGraphInclusive.connectedComponentMk c₀.out ≠ c := by
        simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hout_not_mem
      simp [hneq]
    · intro hc₀
      exact False.elim (hc₀ (Finset.mem_univ _))
  have hsingle :
      (∑ c : D.toSimpleGraphInclusive.ConnectedComponent,
          g c *
            (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c then (1 : ℚ) else 0)) =
        g c₀ := by
    calc
      (∑ c : D.toSimpleGraphInclusive.ConnectedComponent,
          g c *
            (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c then (1 : ℚ) else 0)) =
        g c₀ *
          (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c₀ then (1 : ℚ) else 0) :=
            hsingle'
      _ = g c₀ * (1 : ℚ) := by
            have hcc : D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c₀ := c₀.out_eq
            have hif :
                (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c₀ then (1 : ℚ) else 0) =
                  1 := by
              simp [hcc]
            rw [hif]
      _ = g c₀ := by ring
  calc
    g c₀ = (∑ c : D.toSimpleGraphInclusive.ConnectedComponent,
        g c *
          (if D.toSimpleGraphInclusive.connectedComponentMk c₀.out = c then (1 : ℚ) else 0)) := by
            symm
            exact hsingle
    _ = 0 := hEval

/-- The connected-component indicator family spans the whole transpose
kernel. -/
private lemma top_le_span_range_incidenceMatrix_transpose_ker_componentIndicator [Fintype V] [DecidableEq V]
    [DecidableEq D.toSimpleGraphInclusive.ConnectedComponent] :
    ⊤ ≤ Submodule.span ℚ (Set.range (D.incidenceMatrix_transpose_ker_componentIndicator)) := by
  classical
  let _ : Fintype D.toSimpleGraphInclusive.ConnectedComponent := Fintype.ofFinite _
  intro x _
  rw [Submodule.mem_span_range_iff_exists_fun]
  use fun c ↦ x.val c.out
  have hx :
      ∀ i j : V, D.toSimpleGraphInclusive.Reachable i j → x.val i = x.val j := by
    have hxker : Matrix.mulVec (Matrix.transpose D.incidenceMatrix) x.val = 0 := by
      exact x.2
    exact (D.incidenceMatrix_transpose_mulVec_eq_zero_iff_forall_reachable).1 hxker
  -- Evaluating at a vertex collapses the component-indicator sum to its own component.
  ext v
  rw [AddSubmonoid.coe_finsetSum]
  simp only [incidenceMatrix_transpose_ker_componentIndicator, SetLike.mk_smul_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  let c : D.toSimpleGraphInclusive.ConnectedComponent := D.toSimpleGraphInclusive.connectedComponentMk v
  have hsingle' :
      (∑ d : D.toSimpleGraphInclusive.ConnectedComponent,
          x.val d.out *
            (if D.toSimpleGraphInclusive.connectedComponentMk v = d then (1 : ℚ) else 0)) =
        x.val c.out *
          (if D.toSimpleGraphInclusive.connectedComponentMk v = c then (1 : ℚ) else 0) := by
    refine Finset.sum_eq_single c ?_ ?_
    · intro d _ hdc
      have hneq : D.toSimpleGraphInclusive.connectedComponentMk v ≠ d := by
        intro hEq
        exact hdc hEq.symm
      simp [hneq]
    · intro hc
      exact False.elim (hc (Finset.mem_univ _))
  have hsingle :
      (∑ d : D.toSimpleGraphInclusive.ConnectedComponent,
          x.val d.out *
            (if D.toSimpleGraphInclusive.connectedComponentMk v = d then (1 : ℚ) else 0)) =
        x.val c.out := by
    simpa only [c, ite_true, mul_one] using hsingle'
  rw [hsingle]
  have hv_mem : v ∈ c.supp := by
    simp [c]
  have hreach : D.toSimpleGraphInclusive.Reachable c.out v :=
    c.reachable_of_mem_supp c.out_eq hv_mem
  simpa using hx c.out v hreach

/-- A basis of the transpose-incidence kernel indexed by connected
components of `D.toSimpleGraphInclusive`, with the component indicators as basis vectors. -/
@[expose] noncomputable def incidenceMatrix_transpose_ker_basis [Fintype V] [DecidableEq V]
    [DecidableEq D.toSimpleGraphInclusive.ConnectedComponent] :
    Module.Basis D.toSimpleGraphInclusive.ConnectedComponent ℚ
      (LinearMap.ker (Matrix.toLin' (Matrix.transpose D.incidenceMatrix))) :=
  Module.Basis.mk (v := D.incidenceMatrix_transpose_ker_componentIndicator)
    (by exact linearIndependent_incidenceMatrix_transpose_ker_componentIndicator D)
    (by exact top_le_span_range_incidenceMatrix_transpose_ker_componentIndicator D)

/-- The transpose-incidence kernel has dimension equal to the number of
connected components of the underlying undirected graph. -/
theorem card_connectedComponent_eq_finrank_ker_toLin'_incidenceMatrix_transpose
    [Fintype V] [DecidableEq V] :
    Nat.card D.toSimpleGraphInclusive.ConnectedComponent =
      Module.finrank ℚ (Matrix.toLin' (Matrix.transpose D.incidenceMatrix)).ker := by
  classical
  let _ : Fintype D.toSimpleGraphInclusive.ConnectedComponent := Fintype.ofFinite _
  -- The basis above identifies the kernel dimension with the finite number of components.
  rw [Nat.card_eq_fintype_card, Module.finrank_eq_card_basis
    (D.incidenceMatrix_transpose_ker_basis)]

/-- The rank of the incidence matrix equals the number of vertices minus the
number of connected components of the underlying undirected graph. -/
theorem incidenceMatrix_rank_eq_card_vertices_sub_card_connectedComponents
    [Fintype V] [DecidableRel D.Adj] :
    (D.incidenceMatrix).rank =
      Fintype.card V - Fintype.card D.toSimpleGraphInclusive.ConnectedComponent := by
  classical
  have hker :
      Module.finrank ℚ (Matrix.toLin' (Matrix.transpose D.incidenceMatrix)).ker =
        Nat.card D.toSimpleGraphInclusive.ConnectedComponent := by
    -- The previously constructed kernel basis identifies the kernel dimension with the component
    -- count, stated with `Nat.card` to avoid competing `Fintype` instances.
    simpa using
      (D.card_connectedComponent_eq_finrank_ker_toLin'_incidenceMatrix_transpose).symm
  have hsum :
      (Matrix.transpose D.incidenceMatrix).rank +
          Nat.card D.toSimpleGraphInclusive.ConnectedComponent =
        Fintype.card V := by
    -- The domain of the transpose is the vertex function space.
    rw [Matrix.rank, ← Matrix.toLin'_apply', ← hker]
    exact (LinearMap.finrank_range_add_finrank_ker
      (Matrix.toLin' (Matrix.transpose D.incidenceMatrix))).trans (by simp)
  have hsum' :
      (D.incidenceMatrix).rank +
          Nat.card D.toSimpleGraphInclusive.ConnectedComponent =
        Fintype.card V := by
    -- `rank A = rank Aᵀ`, so the transpose identity is already the desired cardinality equation.
    calc
      (D.incidenceMatrix).rank +
          Nat.card D.toSimpleGraphInclusive.ConnectedComponent =
            (Matrix.transpose D.incidenceMatrix).rank +
              Nat.card D.toSimpleGraphInclusive.ConnectedComponent := by
                rw [Matrix.rank_transpose]
      _ = Fintype.card V := hsum
  have hcomp :
      Nat.card D.toSimpleGraphInclusive.ConnectedComponent =
        @Fintype.card D.toSimpleGraphInclusive.ConnectedComponent SetLike.instFintype := by
    exact
      @Nat.card_eq_fintype_card D.toSimpleGraphInclusive.ConnectedComponent SetLike.instFintype
  have hrank_nat :
      (D.incidenceMatrix).rank =
        Fintype.card V - Nat.card D.toSimpleGraphInclusive.ConnectedComponent := by
    exact Nat.eq_sub_of_add_eq hsum'
  -- Solve the resulting additive cardinality identity for the rank term.
  exact hrank_nat.trans (congrArg (fun n ↦ Fintype.card V - n) hcomp)

end Digraph
