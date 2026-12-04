module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Combinatorics.SimpleGraph.CutCoordinates
public import ReasLib.Optimization.IntegerProgramming.TravelingSalesmanPolytope
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.LinearAlgebra.Dual.Kernel
import ReasLib.Optimization.Constraints.ExposedFace
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subtour facets of the traveling salesman polytope

Every Hamiltonian tour crosses a nontrivial cut at least twice. If both shores
have at least two vertices, the tours crossing exactly twice span a facet of
the traveling salesman polytope. The module proves the dimension bound using
tours that visit the two shores in consecutive blocks, and transports the facet
to reindexed edge coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.4.
-/

open SimpleGraph
open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace TravelingSalesmanPolytope

/-- The subtour cut value of an edge vector is its dot product with the cut incidence vector. -/
def subtourValue
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) : ℝ :=
  completeGraphCutIncidenceVector S ⬝ᵥ x

/-- `subtourValue` unfolds to the corresponding cut-incidence
dot product. -/
theorem subtourValue_eq_dotProduct
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    subtourValue S x = completeGraphCutIncidenceVector S ⬝ᵥ x :=
  rfl

/-- The subtour face is the traveling-salesman equality face cut out by
the canonical cut functional. -/
def subtourFace (n : ℕ) (S : Finset (Fin n)) :
    Set (complete_graph_edges n → ℝ) :=
  {x | x ∈ travelingSalesmanPolytope n ∧ subtourValue S x = 2}

/-- Membership in the subtour face means TSP membership together with
equality in the cut-incidence equation. -/
theorem mem_subtourFace_iff
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    x ∈ subtourFace n S ↔
      x ∈ travelingSalesmanPolytope n ∧ subtourValue S x = 2 :=
  Iff.rfl

/-- The subtour face can also be read as the equality set of the negated
cut-incidence inequality. -/
theorem mem_subtourFace_iff_neg_dotProduct
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    x ∈ subtourFace n S ↔
      x ∈ travelingSalesmanPolytope n ∧ (-completeGraphCutIncidenceVector S) ⬝ᵥ x = -2 := by
  -- Rewrite the cut value as a dot product and negate both sides of the equality.
  rw [mem_subtourFace_iff, subtourValue_eq_dotProduct]
  constructor
  · rintro ⟨hx, hxeq⟩
    exact ⟨hx, by rw [neg_dotProduct, hxeq]⟩
  · rintro ⟨hx, hxeq⟩
    have hxeq' : completeGraphCutIncidenceVector S ⬝ᵥ x = 2 := by
      simpa [neg_dotProduct] using congrArg Neg.neg hxeq
    exact ⟨hx, hxeq'⟩

/-- The subtour face is the
canonical equality face for the negated cut inequality. -/
private lemma subtourEliminationFace_eq_faceSet
    {n : ℕ} (S : Finset (Fin n)) :
    subtourFace n S =
      face_set (travelingSalesmanPolytope n) (-completeGraphCutIncidenceVector S) (-2) := by
  -- Put both descriptions into their common membership normal form.
  ext x
  rw [mem_subtourFace_iff_neg_dotProduct, mem_face_set_iff]

/-- Every direction of an
inhabited subtour face is an ambient TSP direction annihilated by its cut functional. -/
private lemma subtourFaceDirection_le_ambientInfCutKernel
    {n : ℕ} (S : Finset (Fin n))
    (_hface : (subtourFace n S).Nonempty) :
    (affineSpan ℝ (subtourFace n S)).direction ≤
      (affineSpan ℝ (travelingSalesmanPolytope n)).direction ⊓
        LinearMap.ker ((dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S)) := by
  have hface_subset :
      subtourFace n S ⊆ travelingSalesmanPolytope n := by
    intro x hx
    exact (mem_subtourFace_iff S x).1 hx |>.1
  have hambient :
      (affineSpan ℝ (subtourFace n S)).direction ≤
        (affineSpan ℝ (travelingSalesmanPolytope n)).direction := by
    -- Affine-span monotonicity supplies the ambient-direction component.
    exact AffineSubspace.direction_le (affineSpan_mono ℝ hface_subset)
  have hlevel :
      ∀ ⦃x : complete_graph_edges n → ℝ⦄,
        x ∈ subtourFace n S →
          (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S) x = 2 := by
    intro x hx
    simpa [dotProductEquiv_apply_apply, subtourValue_eq_dotProduct] using
      (mem_subtourFace_iff S x).1 hx |>.2
  have hkernel :
      (affineSpan ℝ (subtourFace n S)).direction ≤
        LinearMap.ker ((dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S)) := by
    -- Differences of points on one cut level have zero cut evaluation.
    exact LinearMap.affineSpan_direction_le_ker_of_eq_on _ hlevel
  intro v hv
  exact ⟨hambient hv, hkernel hv⟩

/-- Nonemptiness, validity, and
the codimension-one direction equation assemble the subtour equality slice into a facet. -/
private lemma subtourEliminationFace_isFacetOf_of_finrank
    {n : ℕ} (S : Finset (Fin n))
    (hface : (subtourFace n S).Nonempty)
    (hvalid :
      is_valid_inequality (travelingSalesmanPolytope n) (-completeGraphCutIncidenceVector S) (-2))
    (hfinrank :
      Module.finrank ℝ (affineSpan ℝ (subtourFace n S)).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ (travelingSalesmanPolytope n)).direction) :
    IsFacetOf (travelingSalesmanPolytope n) (subtourFace n S) := by
  rw [isFacetOf_iff]
  refine ⟨hface, ?_, hfinrank⟩
  -- The valid inequality exposes precisely its equality slice.
  rw [subtourEliminationFace_eq_faceSet S]
  exact isExposed_face_set_of_valid_inequality hvalid

/-- Two distinct vertices determine a complete-graph edge coordinate. -/
private lemma subtourEdge_notDiag {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by
  -- Diagonality of an unordered pair is exactly equality of its endpoints.
  simpa [Sym2.mk_isDiag_iff] using huv

/-- The complete-graph edge joining two distinct vertices. -/
private def subtourEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) : complete_graph_edges n :=
  ⟨s(u, v), subtourEdge_notDiag huv⟩

/-- Membership in a concrete edge is endpoint membership. -/
private lemma mem_subtourEdge_iff {n : ℕ} (u v z : Fin n) (huv : u ≠ v) :
    z ∈ ((subtourEdge u v huv : complete_graph_edges n) : Sym2 (Fin n)) ↔ z = u ∨ z = v := by
  -- Unfold the unordered pair and use the standard membership computation.
  simp [subtourEdge, Sym2.mem_iff]

/-- The size hypotheses provide two distinct vertices on each side of
the cut. -/
private lemma exists_two_vertices_on_each_shore
    {n : ℕ} (S : Finset (Fin n))
    (hS_lower : 2 ≤ S.card) (hS_upper : S.card ≤ n - 2) :
    ∃ a b i j : Fin n,
      a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ i ∉ S ∧ j ∉ S ∧ i ≠ j := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hbErase⟩ : (S.erase a).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  have hb : b ∈ S := (Finset.mem_erase.mp hbErase).2
  have hab : a ≠ b := (Finset.mem_erase.mp hbErase).1.symm
  let Sc : Finset (Fin n) := Sᶜ
  have hScCard : Sc.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hScLower : 2 ≤ Sc.card := by
    rw [hScCard]
    omega
  obtain ⟨i, hiSc⟩ := Finset.card_pos.mp (by omega : 0 < Sc.card)
  obtain ⟨j, hjErase⟩ : (Sc.erase i).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiSc]; omega)
  have hjSc : j ∈ Sc := (Finset.mem_erase.mp hjErase).2
  have hi : i ∉ S := by simpa [Sc] using hiSc
  have hj : j ∉ S := by simpa [Sc] using hjSc
  have hij : i ≠ j := (Finset.mem_erase.mp hjErase).1.symm
  exact ⟨a, b, i, j, ha, hb, hab, hi, hj, hij⟩

/-- Every shore can be enumerated first by a permutation of the ambient
vertex set. -/
private lemma exists_subtour_block_order {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, i ∈ S ↔ (σ i : ℕ) < S.card := by
  classical
  let splitIndex : Fin n ≃ ↥S ⊕ {i // i ∉ S} :=
    (Equiv.sumCompl fun i : Fin n ↦ i ∈ S).symm
  let shoreIndex : ↥S ≃ Fin S.card := Finset.equivFin S
  let complSubtype : {i : Fin n // i ∉ S} ≃ ↥(Sᶜ) :=
    { toFun := fun i ↦
        match i with
        | ⟨j, hj⟩ => ⟨j, by simpa [Finset.mem_compl] using hj⟩
      invFun := fun i ↦
        match i with
        | ⟨j, hj⟩ => ⟨j, by simpa [Finset.mem_compl] using hj⟩
      left_inv := by
        intro i
        cases i
        rfl
      right_inv := by
        intro i
        cases i
        rfl }
  let complIndexKc : ↥(Sᶜ) ≃ Fin (n - S.card) :=
    Finset.equivFinOfCardEq (by simp [Finset.card_compl, Fintype.card_fin])
  let complIndex : {i : Fin n // i ∉ S} ≃ Fin (n - S.card) :=
    complSubtype.trans complIndexKc
  have hcard : S.card + (n - S.card) = n := by
    simpa [Fintype.card_fin] using Nat.add_sub_of_le (Finset.card_le_univ S)
  let σ : Equiv.Perm (Fin n) :=
    ((splitIndex.trans (Equiv.sumCongr shoreIndex complIndex)).trans finSumFinEquiv).trans
      (Fin.castOrderIso hcard).toEquiv
  refine ⟨σ, ?_⟩
  intro i
  constructor
  · intro hi
    -- A shore vertex lands in the initial summand of the concatenated index.
    simp [σ, splitIndex, shoreIndex, complSubtype, complIndexKc, complIndex, hi]
  · intro hiσ
    by_contra hiS
    have hσi :
        (σ i : ℕ) = S.card + ((complIndex ⟨i, hiS⟩ : Fin (n - S.card)) : ℕ) := by
      simp [σ, splitIndex, shoreIndex, complSubtype, complIndexKc, complIndex, hiS]
    omega

/-- On a tour whose position-membership predicate is an initial segment,
a path edge crosses the shore exactly at the segment boundary. -/
private lemma cutIncidenceVector_pathEdgeOfIndex_of_initialSegment
    {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (k : Fin (n - 1)) :
    completeGraphCutIncidenceVector S (path_edge_of_index σ k) =
      if ((k : ℕ) < p) = ((k : ℕ) + 1 < p) then 0 else 1 := by
  -- Unfolding one path edge exposes its consecutive positions; the block-order hypothesis then
  -- rewrites both endpoint memberships.
  unfold path_edge_of_index
  rw [completeGraphCutIncidenceVector_apply_pair]
  simp only [hσ]

/-- The internal path of a block-ordered tour crosses the shore once. -/
private lemma blockOrderedPath_cutSum_eq_one
    {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (σ : Equiv.Perm (Fin n))
    (hpLower : 1 ≤ p) (hpUpper : p ≤ n - 1)
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p) :
    (hamiltonian_path_edge_finset σ).sum (completeGraphCutIncidenceVector S) = 1 := by
  let boundary : Fin (n - 1) := ⟨p - 1, by omega⟩
  rw [hamiltonian_path_edge_finset, Finset.sum_image]
  · rw [Finset.sum_eq_single boundary]
    · rw [cutIncidenceVector_pathEdgeOfIndex_of_initialSegment S p σ hσ]
      simp [boundary]
      omega
    · intro k hk hkNe
      rw [cutIncidenceVector_pathEdgeOfIndex_of_initialSegment S p σ hσ]
      have hkValNe : k.1 ≠ p - 1 := by
        intro hkVal
        apply hkNe
        exact Fin.ext hkVal
      by_cases hkp : k.1 < p
      · have hkSucc : k.1 + 1 < p := by omega
        simp [hkp, hkSucc]
      · have hkSucc : ¬ k.1 + 1 < p := by omega
        simp [hkp, hkSucc]
    · simp
  · intro a ha b hb hab
    exact path_edge_of_index_injective σ hab

/-- Dotting a cut vector with a tour incidence vector is the sum of the
cut coordinates over the tour-edge finset. -/
private lemma cutIncidenceVector_dot_tourIncidence
    {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    completeGraphCutIncidenceVector S ⬝ᵥ hamiltonian_tour_incidence_vector σ =
      (hamiltonian_tour_edge_finset σ).sum (completeGraphCutIncidenceVector S) := by
  -- The tour vector is the indicator of its edge finset.
  calc
    completeGraphCutIncidenceVector S ⬝ᵥ hamiltonian_tour_incidence_vector σ =
        ∑ e : complete_graph_edges n,
          if e ∈ hamiltonian_tour_edge_finset σ then completeGraphCutIncidenceVector S e else 0 := by
            refine Finset.sum_congr rfl ?_
            intro e he
            have hindicator : hamiltonian_tour_incidence_vector σ e =
                (if e ∈ hamiltonian_tour_edge_finset σ then (1 : ℝ) else 0) := by
              unfold hamiltonian_tour_incidence_vector
              exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
            rw [hindicator, mul_ite, mul_one, mul_zero]
    _ = (hamiltonian_tour_edge_finset σ).sum (completeGraphCutIncidenceVector S) := by
      rw [← Finset.sum_filter]
      simp

/-- The internal edges of the shore `S`, in complete-graph
coordinates. -/
private def subtourInternalEdges {n : ℕ} (S : Finset (Fin n)) :
    Finset (complete_graph_edges n) :=
  Finset.univ.filter fun e ↦ e.1.out.1 ∈ S ∧ e.1.out.2 ∈ S

/-- The canonical endpoints of a complete-graph edge are distinct. -/
private lemma completeGraphEdge_out_ne {n : ℕ} (e : complete_graph_edges n) :
    e.1.out.1 ≠ e.1.out.2 := by
  -- Equality of the canonical endpoints would make the underlying unordered pair diagonal.
  intro h
  apply e.2
  rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
  exact h

/-- The cut coordinate at an edge is read from its canonical
endpoints. -/
private lemma cutIncidenceVector_apply_out {n : ℕ} (S : Finset (Fin n))
    (e : complete_graph_edges n) :
    completeGraphCutIncidenceVector S e =
      if (e.1.out.1 ∈ S) = (e.1.out.2 ∈ S) then 0 else 1 := by
  -- Replace the unordered edge by its canonical representative before applying the pair formula.
  have hdiag : ¬ (s(e.1.out.1, e.1.out.2) : Sym2 (Fin n)).IsDiag := by
    simpa [Sym2.mk_isDiag_iff] using completeGraphEdge_out_ne e
  have hpair := completeGraphCutIncidenceVector_apply_pair S e.1.out.1 e.1.out.2 hdiag
  simpa [e.1.out_eq] using hpair

/-- Filtering two distinct endpoints by a shore has the expected
zero-one-two cardinality. -/
private lemma pairFilterCard_of_ne
    {n : ℕ} (a b : Fin n) (hab : a ≠ b) (S : Finset (Fin n)) :
    (((({a, b} : Finset (Fin n)).filter fun v ↦ v ∈ S).card : ℕ) : ℝ) =
      if a ∈ S ∧ b ∈ S then 2 else if a ∈ S ∨ b ∈ S then 1 else 0 := by
  -- Compute the filtered pair in each endpoint-membership case.
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · have hfilter : ({a, b} : Finset (Fin n)).filter (fun v ↦ v ∈ S) = {a, b} := by
        ext v
        constructor
        · intro hv
          exact (Finset.mem_filter.mp hv).1
        · intro hv
          refine Finset.mem_filter.mpr ⟨hv, ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simp [ha]
          · rw [Finset.mem_singleton.mp hv']
            simp [hb]
      rw [hfilter]
      simp [ha, hb, hab]
    · have hfilter : ({a, b} : Finset (Fin n)).filter (fun v ↦ v ∈ S) = {a} := by
        ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv, hvS⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simp
          · exfalso
            rw [Finset.mem_singleton.mp hv'] at hvS
            exact hb hvS
        · intro hv
          rcases Finset.mem_singleton.mp hv with rfl
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · simp
          · simpa using ha
      rw [hfilter]
      simp [ha, hb]
  · by_cases hb : b ∈ S
    · have hfilter : ({a, b} : Finset (Fin n)).filter (fun v ↦ v ∈ S) = {b} := by
        ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv, hvS⟩
          rcases Finset.mem_insert.mp hv with hv' | hvb
          · exfalso
            exact ha (hv' ▸ hvS)
          · simpa using hvb
        · intro hv
          rcases Finset.mem_singleton.mp hv with rfl
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · simp
          · simpa using hb
      rw [hfilter]
      simp [ha, hb]
    · have hfilter : ({a, b} : Finset (Fin n)).filter (fun v ↦ v ∈ S) = ∅ := by
        ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv, hvS⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (ha hvS).elim
          · exact (hb (by rw [Finset.mem_singleton.mp hv'] at hvS; exact hvS)).elim
        · intro hv
          simp at hv
      rw [hfilter]
      simp [ha, hb]

/-- Summing over shore endpoints counts an internal edge twice and a
cut edge once. -/
private lemma endpointContribution_eq_internal_add_cut
    {n : ℕ} (S : Finset (Fin n)) (e : complete_graph_edges n)
    (x : complete_graph_edges n → ℝ) :
    S.sum (fun v ↦ if v ∈ (e : Sym2 (Fin n)) then x e else 0) =
      (if e ∈ subtourInternalEdges S then 2 * x e else 0) +
        completeGraphCutIncidenceVector S e * x e := by
  -- Rewrite the endpoint sum as a filtered-cardinality multiple and classify the two endpoints.
  have hfilter :
      S.filter (fun v ↦ v ∈ (e : Sym2 (Fin n))) =
        ((e : Sym2 (Fin n)).toFinset.filter fun v ↦ v ∈ S) := by
    ext v
    simp [Sym2.mem_toFinset, and_comm]
  have hout : ((e : Sym2 (Fin n)).toFinset) = {e.1.out.1, e.1.out.2} := by
    calc
      _ = (s(e.1.out.1, e.1.out.2)).toFinset := by simp [e.1.out_eq]
      _ = _ := Sym2.toFinset_mk_eq
  calc
    S.sum (fun v ↦ if v ∈ (e : Sym2 (Fin n)) then x e else 0) =
        (S.filter fun v ↦ v ∈ (e : Sym2 (Fin n))).sum (fun _ ↦ x e) := by
          rw [Finset.sum_filter]
    _ = (((e : Sym2 (Fin n)).toFinset.filter fun v ↦ v ∈ S).sum (fun _ ↦ x e)) := by
          rw [hfilter]
    _ = (((((e : Sym2 (Fin n)).toFinset.filter fun v ↦ v ∈ S).card : ℕ) : ℝ) * x e) := by
          simp [Finset.sum_const, mul_comm]
    _ = (if e ∈ subtourInternalEdges S then 2 * x e else 0) +
          completeGraphCutIncidenceVector S e * x e := by
          rw [hout, pairFilterCard_of_ne e.1.out.1 e.1.out.2
            (completeGraphEdge_out_ne e) S, cutIncidenceVector_apply_out]
          by_cases ha : e.1.out.1 ∈ S <;> by_cases hb : e.1.out.2 ∈ S <;>
            simp [subtourInternalEdges, ha, hb]

/-- Summing the degree equations over `S` gives the usual internal-edge
and cut double-count identity. -/
private lemma sumIncidentEdges_eq_twiceInternal_add_cut
    {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    ∑ v ∈ S,
        ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).map
          completeGraphEdgeEquiv.symm.toEmbedding).sum x =
      2 * (subtourInternalEdges S).sum x + dotProduct (completeGraphCutIncidenceVector S) x := by
  -- Swap the vertex and edge sums, then use the endpoint contribution formula coordinatewise.
  calc
    ∑ v ∈ S,
          ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).map
            completeGraphEdgeEquiv.symm.toEmbedding).sum x =
        ∑ v ∈ S, ∑ e : complete_graph_edges n,
          if v ∈ (e : Sym2 (Fin n)) then x e else 0 := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            have hincident :
                (incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).map
                    completeGraphEdgeEquiv.symm.toEmbedding =
                  Finset.univ.filter fun e : complete_graph_edges n ↦
                    v ∈ (e : Sym2 (Fin n)) := by
              ext e
              constructor
              · intro he
                have hmem : v ∈ (e : Sym2 (Fin n)) :=
                  mem_completeGraph_incidentEdgeFinset_iff.1 he
                simpa using hmem
              · intro he
                exact mem_completeGraph_incidentEdgeFinset_iff.2 (by simpa using he)
            rw [hincident, Finset.sum_filter]
    _ = ∑ e : complete_graph_edges n,
          ∑ v ∈ S, (if v ∈ (e : Sym2 (Fin n)) then x e else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ e : complete_graph_edges n,
          ((if e ∈ subtourInternalEdges S then 2 * x e else 0) +
            completeGraphCutIncidenceVector S e * x e) := by
            refine Finset.sum_congr rfl ?_
            intro e he
            exact endpointContribution_eq_internal_add_cut S e x
    _ = (subtourInternalEdges S).sum (fun e ↦ 2 * x e) +
          dotProduct (completeGraphCutIncidenceVector S) x := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_filter]
              have hfilter :
                  (Finset.univ : Finset (complete_graph_edges n)).filter
                      (fun e ↦ e ∈ subtourInternalEdges S) = subtourInternalEdges S := by
                ext e
                simp
              rw [hfilter]
    _ = 2 * (subtourInternalEdges S).sum x + dotProduct (completeGraphCutIncidenceVector S) x := by
            rw [← Finset.mul_sum]

/-- The cut sum of a Hamiltonian-tour indicator is the cardinality of
the tour edges with cut coordinate one. -/
private lemma cutTourSum_eq_card
    {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (hamiltonian_tour_edge_finset σ).sum (completeGraphCutIncidenceVector S) =
      (((hamiltonian_tour_edge_finset σ).filter
        (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card : ℕ) := by
  -- Replace each zero-one cut coordinate by the indicator of its being one.
  calc
    (hamiltonian_tour_edge_finset σ).sum (completeGraphCutIncidenceVector S) =
        ∑ e ∈ hamiltonian_tour_edge_finset σ,
          if completeGraphCutIncidenceVector S e = 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro e he
            rcases CompleteGraphCut.incidenceVector_eq_zero_or_one S e with hzero | hone
            · simp [hzero]
            · simp [hone]
    _ = (((hamiltonian_tour_edge_finset σ).filter
          (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card : ℕ) := by
            simp

/-- Summing a tour indicator on any edge set counts its tour edges. -/
private lemma tourIndicatorSum_eq_card_inter
    {n : ℕ} (T : Finset (complete_graph_edges n)) (σ : Equiv.Perm (Fin n)) :
    T.sum (hamiltonian_tour_incidence_vector σ) =
      (((T ∩ hamiltonian_tour_edge_finset σ).card : ℕ) : ℝ) := by
  -- Rewrite the zero-one tour vector as a filtered constant sum.
  calc
    T.sum (hamiltonian_tour_incidence_vector σ) =
        T.sum (fun e ↦ if e ∈ hamiltonian_tour_edge_finset σ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro e he
          unfold hamiltonian_tour_incidence_vector
          exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    _ = (T.filter fun e ↦ e ∈ hamiltonian_tour_edge_finset σ).sum
          (fun _ ↦ (1 : ℝ)) := by
          rw [Finset.sum_filter]
    _ = (((T ∩ hamiltonian_tour_edge_finset σ).card : ℕ) : ℝ) := by
          have hfilter : T.filter (fun e ↦ e ∈ hamiltonian_tour_edge_finset σ) =
              T ∩ hamiltonian_tour_edge_finset σ := by
            ext e
            simp [Finset.mem_inter]
          rw [hfilter]
          simp

/-- The cut value of a path edge compares membership of its two explicit
consecutive positions. -/
private lemma cutIncidenceVector_pathEdgeOfIndex
    {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    completeGraphCutIncidenceVector S (path_edge_of_index σ k) =
      if (σ ⟨k.1, by omega⟩ ∈ S) = (σ ⟨k.1 + 1, by omega⟩ ∈ S) then 0 else 1 := by
  -- Expose exactly one path edge, then apply the pair evaluation lemma.
  change completeGraphCutIncidenceVector S
      ⟨s(σ ⟨k.1, by omega⟩, σ ⟨k.1 + 1, by omega⟩), _⟩ = _
  rw [completeGraphCutIncidenceVector_apply_pair]

/-- If every consecutive edge has cut value zero, all positions of the
permutation lie on the same side of the cut. -/
private lemma all_positions_same_side_of_path_cut_zero
    {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hzero : ∀ k : Fin (n - 1), completeGraphCutIncidenceVector S (path_edge_of_index σ k) = 0) :
    ∀ m : ℕ, ∀ hm : m < n, σ ⟨m, hm⟩ ∈ S ↔ σ ⟨0, by omega⟩ ∈ S := by
  intro m
  induction m with
  | zero =>
      intro hm
      rfl
  | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      let k : Fin (n - 1) := ⟨m, by omega⟩
      have hedge := hzero k
      have hedge' :
          (if (σ ⟨m, hm'⟩ ∈ S) = (σ ⟨m + 1, hm⟩ ∈ S) then (0 : ℝ) else 1) = 0 := by
        -- The explicit endpoint view avoids the private position names in `path_edge_of_index`.
        simpa [k] using (cutIncidenceVector_pathEdgeOfIndex S σ k).symm.trans hedge
      have hstep : σ ⟨m, hm'⟩ ∈ S ↔ σ ⟨m + 1, hm⟩ ∈ S := by
        by_cases hl : σ ⟨m, hm'⟩ ∈ S <;>
          by_cases hr : σ ⟨m + 1, hm⟩ ∈ S <;> simp_all
      exact hstep.symm.trans (ih hm')

/-- A Hamiltonian tour crossing a nonempty proper shore has a positive
number of cut edges. -/
private lemma cutTourCard_pos
    {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hSnonempty : S.Nonempty) (hSproper : S.card < n) :
    0 < ((hamiltonian_tour_edge_finset σ).filter
      (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card := by
  by_contra hnot
  have hempty : (hamiltonian_tour_edge_finset σ).filter
      (fun e ↦ completeGraphCutIncidenceVector S e = 1) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hnot)
  have hpathZero : ∀ k : Fin (n - 1),
      completeGraphCutIncidenceVector S (path_edge_of_index σ k) = 0 := by
    intro k
    rcases CompleteGraphCut.incidenceVector_eq_zero_or_one S (path_edge_of_index σ k) with hzero | hone
    · exact hzero
    · have hpath : path_edge_of_index σ k ∈ hamiltonian_path_edge_finset σ := by
        simp [hamiltonian_path_edge_finset]
      have htour : path_edge_of_index σ k ∈ hamiltonian_tour_edge_finset σ := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
        rw [Nat.add_comm] at hr
        subst n
        simp [hamiltonian_tour_edge_finset, hpath]
      have : path_edge_of_index σ k ∈
          (hamiltonian_tour_edge_finset σ).filter
            (fun e ↦ completeGraphCutIncidenceVector S e = 1) := by simp [htour, hone]
      simp [hempty] at this
  have hsame := all_positions_same_side_of_path_cut_zero hn S σ hpathZero
  obtain ⟨u, hu⟩ := hSnonempty
  have houtside : ∃ v : Fin n, v ∉ S := by
    by_contra h
    push Not at h
    have hSuniv : S = Finset.univ := by ext v; simp [h v]
    have : S.card = n := by simp [hSuniv]
    omega
  obtain ⟨v, hv⟩ := houtside
  have hzeroMem : σ ⟨0, by omega⟩ ∈ S := by
    have hu' : σ ⟨(σ.symm u).1, (σ.symm u).2⟩ ∈ S := by simpa using hu
    exact (hsame (σ.symm u).1 (σ.symm u).2).mp hu'
  have hv' : σ ⟨(σ.symm v).1, (σ.symm v).2⟩ ∈ S :=
    (hsame (σ.symm v).1 (σ.symm v).2).mpr hzeroMem
  exact hv (by simpa using hv')

/-- Every tour generator crosses a proper nontrivial shore at least
twice. -/
lemma two_le_tour_cutValue
    {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n))
    (hS_lower : 2 ≤ S.card) (hS_upper : S.card ≤ n - 2)
    (σ : Equiv.Perm (Fin n)) :
    2 ≤ dotProduct (completeGraphCutIncidenceVector S) (hamiltonian_tour_incidence_vector σ) := by
  have hxpoly : hamiltonian_tour_incidence_vector σ ∈ travelingSalesmanPolytope n := by
    rw [travelingSalesmanPolytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self σ)
  have hxdegree : hamiltonian_tour_incidence_vector σ ∈
      travelingSalesmanDegreeConstraintSet n := by
    have hspan := affineSpan_travelingSalesmanPolytope_eq_degreeConstraintSet n (by omega)
    rw [← hspan]
    exact subset_affineSpan ℝ _ hxpoly
  have hdegree := mem_travelingSalesmanDegreeConstraintSet_iff.mp hxdegree
  have hdegreeSum :
      ∑ v ∈ S,
          ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).map
            completeGraphEdgeEquiv.symm.toEmbedding).sum
              (hamiltonian_tour_incidence_vector σ) = 2 * (S.card : ℝ) := by
    calc
      _ = ∑ v ∈ S, (2 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        exact hdegree v
      _ = 2 * (S.card : ℝ) := by simp [mul_comm]
  have hcount := sumIncidentEdges_eq_twiceInternal_add_cut S
    (hamiltonian_tour_incidence_vector σ)
  have hinternal : (subtourInternalEdges S).sum (hamiltonian_tour_incidence_vector σ) =
      ((((subtourInternalEdges S) ∩ hamiltonian_tour_edge_finset σ).card : ℕ) : ℝ) := by
    -- A tour incidence vector is the indicator of its edge finset.
    exact tourIndicatorSum_eq_card_inter (subtourInternalEdges S) σ
  have hcut : dotProduct (completeGraphCutIncidenceVector S) (hamiltonian_tour_incidence_vector σ) =
      ((((hamiltonian_tour_edge_finset σ).filter
        (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card : ℕ) : ℝ) := by
    rw [cutIncidenceVector_dot_tourIncidence]
    exact cutTourSum_eq_card S σ
  have hcountReal :
      2 * ((((subtourInternalEdges S) ∩ hamiltonian_tour_edge_finset σ).card : ℕ) : ℝ) +
          ((((hamiltonian_tour_edge_finset σ).filter
            (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card : ℕ) : ℝ) =
        2 * (S.card : ℝ) := by
    linarith
  have hcountNat :
      2 * ((subtourInternalEdges S ∩ hamiltonian_tour_edge_finset σ).card : ℕ) +
          ((hamiltonian_tour_edge_finset σ).filter
            (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card = 2 * S.card := by
    exact_mod_cast hcountReal
  have hpositive := cutTourCard_pos (by omega) S σ
    (Finset.card_pos.mp (by omega)) (by omega)
  have htwo : 2 ≤ ((hamiltonian_tour_edge_finset σ).filter
      (fun e ↦ completeGraphCutIncidenceVector S e = 1)).card := by omega
  rw [hcut]
  exact_mod_cast htwo

/-- The endpoints of the `k`-th path edge are the vertices in positions
`k` and `k + 1`. -/
private lemma mem_pathEdgeOfIndex_iff
    {n : ℕ} (p : Fin n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    p ∈ ((path_edge_of_index σ k : complete_graph_edges n) : Sym2 (Fin n)) ↔
      p = σ ⟨k.1, by omega⟩ ∨ p = σ ⟨k.1 + 1, by omega⟩ := by
  -- Expose the two consecutive positions once, so later arguments do not depend on the private
  -- implementation names used by the path-edge constructor.
  change
    p ∈ (s(σ ⟨k.1, by omega⟩, σ ⟨k.1 + 1, by omega⟩) : Sym2 (Fin n)) ↔
      p = σ ⟨k.1, by omega⟩ ∨ p = σ ⟨k.1 + 1, by omega⟩
  simp [Sym2.mem_iff]

/-- An initial nontrivial block has exactly two boundary edges in its
block-ordered Hamiltonian tour. -/
private lemma blockOrderedTour_cutValue_eq_two
    {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (σ : Equiv.Perm (Fin n))
    (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p) :
    completeGraphCutIncidenceVector S ⬝ᵥ hamiltonian_tour_incidence_vector σ = 2 := by
  have hnTwo : 2 ≤ n := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnTwo
  rw [Nat.add_comm] at hm
  subst n
  have hpathSum :
      (hamiltonian_path_edge_finset σ).sum (completeGraphCutIncidenceVector S) = 1 :=
    blockOrderedPath_cutSum_eq_one S p σ (by omega) (by omega) hσ
  have hfirst : σ 0 ∈ S := by
    apply (hσ 0).2
    simpa using (show 0 < p by omega)
  have hlast : σ (hamiltonian_tour_last_position m) ∉ S := by
    intro hlastMem
    have hlastLt := (hσ (hamiltonian_tour_last_position m)).1 hlastMem
    simp [hamiltonian_tour_last_position] at hlastLt
    omega
  have hcloseValue :
      completeGraphCutIncidenceVector S (hamiltonian_tour_closing_edge σ) = 1 := by
    rw [hamiltonian_tour_closing_edge, completeGraphCutIncidenceVector_apply_pair]
    simp [hfirst, hlast]
  have hcloseNotPath :
      hamiltonian_tour_closing_edge σ ∉ hamiltonian_path_edge_finset σ := by
    intro hmem
    rw [hamiltonian_path_edge_finset, Finset.mem_image] at hmem
    rcases hmem with ⟨k, hk, hedge⟩
    have hcutEq := congrArg (completeGraphCutIncidenceVector S) hedge
    rw [hcloseValue,
      cutIncidenceVector_pathEdgeOfIndex_of_initialSegment S p σ hσ] at hcutEq
    have hkBoundary : k.1 = p - 1 := by
      by_cases hkp : k.1 < p
      · by_cases hkSucc : k.1 + 1 < p
        · simp [hkp, hkSucc] at hcutEq
        · omega
      · simp [hkp] at hcutEq
        omega
    have hzeroMem :
        σ 0 ∈ ((path_edge_of_index σ k : complete_graph_edges (m + 2)) :
          Sym2 (Fin (m + 2))) := by
      rw [hedge]
      simp [hamiltonian_tour_closing_edge, Sym2.mem_iff]
    rcases (mem_pathEdgeOfIndex_iff  (σ 0) σ k).1 hzeroMem with hzeroMem | hzeroMem
    · have hzero := congrArg Fin.val (σ.injective hzeroMem)
      change 0 = k.1 at hzero
      omega
    · have hzero := congrArg Fin.val (σ.injective hzeroMem)
      change 0 = k.1 + 1 at hzero
      omega
  rw [cutIncidenceVector_dot_tourIncidence]
  rw [hamiltonian_tour_edge_finset, Finset.sum_insert hcloseNotPath, hcloseValue, hpathSum]
  norm_num

/-- Split the ambient position set into its initial `p` positions and
the remaining positions. -/
private def subtourBlockIndexEquiv {n p : ℕ} (hp : p ≤ n) :
    Fin n ≃ Fin p ⊕ Fin (n - p) :=
  (Fin.castOrderIso (Nat.add_sub_of_le hp)).symm.toEquiv.trans finSumFinEquiv.symm

/-- The position occupied by a vertex of the first block. -/
private def subtourLeftPosition {n p : ℕ} (hp : p ≤ n) (i : Fin p) : Fin n :=
  (subtourBlockIndexEquiv hp).symm (Sum.inl i)

/-- The position occupied by a vertex of the second block. -/
private def subtourRightPosition {n p : ℕ} (hp : p ≤ n) (i : Fin (n - p)) : Fin n :=
  (subtourBlockIndexEquiv hp).symm (Sum.inr i)

/-- First-block positions keep their natural indices. -/
@[simp] private lemma subtourLeftPosition_val {n p : ℕ} (hp : p ≤ n) (i : Fin p) :
    (subtourLeftPosition hp i : ℕ) = i := by
  -- The sum-to-`Fin` equivalence places the left summand before the right one.
  simp [subtourLeftPosition, subtourBlockIndexEquiv]

/-- Second-block positions are offset by the first block size. -/
@[simp] private lemma subtourRightPosition_val {n p : ℕ} (hp : p ≤ n)
    (i : Fin (n - p)) :
    (subtourRightPosition hp i : ℕ) = p + i := by
  -- The sum-to-`Fin` equivalence offsets the right summand by `p`.
  simp [subtourRightPosition, subtourBlockIndexEquiv]

/-- Independently permute the two consecutive position blocks. -/
private def subtourBlockPositionPerm {n p : ℕ} (hp : p ≤ n)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) : Equiv.Perm (Fin n) :=
  (subtourBlockIndexEquiv hp).trans
    ((Equiv.sumCongr ρ₁ ρ₂).trans (subtourBlockIndexEquiv hp).symm)

/-- A block tour first permutes within each shore and then applies the
chosen shore enumeration. -/
private def subtourBlockTourPerm {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) : Equiv.Perm (Fin n) :=
  (subtourBlockPositionPerm hp ρ₁ ρ₂).trans σ

/-- The block tour acts by `ρ₁` on first-block positions. -/
@[simp] private lemma subtourBlockTourPerm_apply_left
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) (i : Fin p) :
    subtourBlockTourPerm hp σ ρ₁ ρ₂ (subtourLeftPosition hp i) =
      σ (subtourLeftPosition hp (ρ₁ i)) := by
  -- Conjugating the sum permutation by the block chart gives the claimed action.
  simp [subtourBlockTourPerm, subtourBlockPositionPerm, subtourLeftPosition]

/-- The block tour acts by `ρ₂` on second-block positions. -/
@[simp] private lemma subtourBlockTourPerm_apply_right
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) (i : Fin (n - p)) :
    subtourBlockTourPerm hp σ ρ₁ ρ₂ (subtourRightPosition hp i) =
      σ (subtourRightPosition hp (ρ₂ i)) := by
  -- This is the right-summand companion of the preceding computation.
  simp [subtourBlockTourPerm, subtourBlockPositionPerm, subtourRightPosition]

/-- A block permutation preserves the initial-segment shore
description. -/
private lemma subtourBlockTourPerm_mem_iff
    {n p : ℕ} (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) (t : Fin n) :
    subtourBlockTourPerm hp σ ρ₁ ρ₂ t ∈ S ↔ (t : ℕ) < p := by
  -- Split the position through the two-block chart and compute on its summand.
  generalize ht : subtourBlockIndexEquiv hp t = z
  rcases z with i | j
  · have ht' : t = subtourLeftPosition hp i := by
      apply (subtourBlockIndexEquiv hp).injective
      simp [ht, subtourLeftPosition]
    subst t
    rw [subtourBlockTourPerm_apply_left, hσ]
    simp
  · have ht' : t = subtourRightPosition hp j := by
      apply (subtourBlockIndexEquiv hp).injective
      simp [ht, subtourRightPosition]
    subst t
    rw [subtourBlockTourPerm_apply_right, hσ]
    simp

/-- Every block tour belongs to the tight subtour face. -/
private lemma subtourBlockTour_mem_face
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) :
    hamiltonian_tour_incidence_vector (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) ∈
      subtourFace n S := by
  -- The tour is a polytope generator, and the preserved block order makes its cut value two.
  refine ⟨?_, ?_⟩
  · rw [travelingSalesmanPolytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self _)
  · rw [subtourValue_eq_dotProduct]
    exact blockOrderedTour_cutValue_eq_two S p _ hn hpLower hpUpper
      (subtourBlockTourPerm_mem_iff (by omega) S σ hσ ρ₁ ρ₂)

/-- Inject the first shore's complete-graph coordinates into the ambient
edge space. -/
private def subtourLeftEdge {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (e : complete_graph_edges p) : complete_graph_edges n :=
  ⟨e.1.map (fun i ↦ σ (subtourLeftPosition hp i)), by
    have hinj : Function.Injective (fun i : Fin p ↦ σ (subtourLeftPosition hp i)) := by
      intro i j hij
      have hpos := σ.injective hij
      have hsum := congrArg (subtourBlockIndexEquiv hp) hpos
      simpa [subtourLeftPosition] using hsum
    intro hdiag
    apply e.2
    exact (Sym2.isDiag_map hinj).1 hdiag⟩

/-- Inject the second shore's complete-graph coordinates into the ambient
edge space. -/
private def subtourRightEdge {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (e : complete_graph_edges (n - p)) : complete_graph_edges n :=
  ⟨e.1.map (fun i ↦ σ (subtourRightPosition hp i)), by
    have hinj : Function.Injective
        (fun i : Fin (n - p) ↦ σ (subtourRightPosition hp i)) := by
      intro i j hij
      have hpos := σ.injective hij
      have hsum := congrArg (subtourBlockIndexEquiv hp) hpos
      simpa [subtourRightPosition] using hsum
    intro hdiag
    apply e.2
    exact (Sym2.isDiag_map hinj).1 hdiag⟩

/-- The first-shore edge injection is injective. -/
private lemma subtourLeftEdge_injective
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (subtourLeftEdge hp σ) := by
  intro e f hef
  apply Subtype.ext
  have hinj : Function.Injective (fun i : Fin p ↦ σ (subtourLeftPosition hp i)) := by
    intro i j hij
    have hpos := σ.injective hij
    have hsum := congrArg (subtourBlockIndexEquiv hp) hpos
    simpa [subtourLeftPosition] using hsum
  exact (Sym2.map.injective hinj) (congrArg Subtype.val hef)

/-- The second-shore edge injection is injective. -/
private lemma subtourRightEdge_injective
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (subtourRightEdge hp σ) := by
  intro e f hef
  apply Subtype.ext
  have hinj : Function.Injective
      (fun i : Fin (n - p) ↦ σ (subtourRightPosition hp i)) := by
    intro i j hij
    have hpos := σ.injective hij
    have hsum := congrArg (subtourBlockIndexEquiv hp) hpos
    simpa [subtourRightPosition] using hsum
  exact (Sym2.map.injective hinj) (congrArg Subtype.val hef)

/-- Restrict an ambient edge vector to the two internal shore graphs. -/
private def subtourInternalRestriction {n p : ℕ} (hp : p ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (complete_graph_edges n → ℝ) →ₗ[ℝ]
      (complete_graph_edges p → ℝ) × (complete_graph_edges (n - p) → ℝ) where
  toFun x := (fun e ↦ x (subtourLeftEdge hp σ e), fun e ↦ x (subtourRightEdge hp σ e))
  map_add' x y := by ext e <;> rfl
  map_smul' a x := by ext e <;> rfl

/-- The two projections of an
element of a product submodule lie in their respective factors. -/
private lemma submoduleProd_fst_mem
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) (x : ↥(P.prod Q)) : x.1.1 ∈ P := by
  -- Product-submodule membership records membership of each coordinate.
  exact (Submodule.mem_prod.mp x.2).1

/-- The second projection of a
product-submodule element lies in the second factor. -/
private lemma submoduleProd_snd_mem
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) (x : ↥(P.prod Q)) : x.1.2 ∈ Q := by
  -- Product-submodule membership records membership of each coordinate.
  exact (Submodule.mem_prod.mp x.2).2

/-- Pairing elements of two
submodules gives an element of their product submodule. -/
private lemma submoduleProd_pair_mem
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) (x : P × Q) :
    ((x.1 : M), (x.2 : N)) ∈ P.prod Q := by
  -- Both coordinates carry precisely the membership certificates required by `Submodule.prod`.
  exact Submodule.mem_prod.mpr ⟨x.1.2, x.2.2⟩

/-- The subtype of a product
submodule maps linearly to the product of the two subtypes. -/
private def submoduleProdToProd
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) : ↥(P.prod Q) →ₗ[𝕜] P × Q :=
  (LinearMap.codRestrict P
      ((LinearMap.fst 𝕜 M N).comp (P.prod Q).subtype)
      (submoduleProd_fst_mem P Q)).prod
    (LinearMap.codRestrict Q
      ((LinearMap.snd 𝕜 M N).comp (P.prod Q).subtype)
      (submoduleProd_snd_mem P Q))

/-- The canonical linear map from
a product submodule to the product of its factors is bijective. -/
private lemma submoduleProdToProd_bijective
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) :
    Function.Bijective (submoduleProdToProd P Q) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : P × Q ↦ ((z.1 : M), (z.2 : N))) hxy
  · intro y
    let x : ↥(P.prod Q) :=
      ⟨((y.1 : M), (y.2 : N)), submoduleProd_pair_mem P Q y⟩
    refine ⟨x, ?_⟩
    -- The two coordinate projections recover the original subtype elements.
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

/-- The finrank of a product
submodule is the sum of the finranks of its factors. -/
private lemma finrank_submoduleProd
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N] [Module.Finite 𝕜 M] [Module.Finite 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) :
    Module.finrank 𝕜 ↥(P.prod Q) = Module.finrank 𝕜 P + Module.finrank 𝕜 Q := by
  let e := LinearEquiv.ofBijective (submoduleProdToProd P Q)
    (submoduleProdToProd_bijective P Q)
  -- Transport finrank across the canonical equivalence, then use the ambient product formula.
  calc
    Module.finrank 𝕜 ↥(P.prod Q) = Module.finrank 𝕜 (P × Q) := e.finrank_eq
    _ = Module.finrank 𝕜 P + Module.finrank 𝕜 Q := Module.finrank_prod

/-- Positions from opposite blocks determine a non-diagonal ambient
edge. -/
private lemma subtourCrossEdge_notDiag
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin p) (j : Fin (n - p)) :
    ¬ (s(σ (subtourLeftPosition hp i), σ (subtourRightPosition hp j)) :
        Sym2 (Fin n)).IsDiag := by
  -- Equality of the endpoints would identify the two distinct summands of the block chart.
  rw [Sym2.mk_isDiag_iff]
  intro hij
  have hpos := σ.injective hij
  have hchart := congrArg (subtourBlockIndexEquiv hp) hpos
  simp [subtourLeftPosition, subtourRightPosition] at hchart

/-- The ambient edge joining one position from each shore block. -/
private def subtourCrossEdge
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n))
    (i : Fin p) (j : Fin (n - p)) : complete_graph_edges n :=
  ⟨s(σ (subtourLeftPosition hp i), σ (subtourRightPosition hp j)),
    subtourCrossEdge_notDiag hp σ i j⟩

/-- The two local endpoints uniquely determine an ambient cross edge. -/
private lemma subtourCrossEdge_injective
    {n p : ℕ} (hp : p ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective
      (fun z : Fin p × Fin (n - p) ↦ subtourCrossEdge hp σ z.1 z.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hedge
  have hsym := congrArg Subtype.val hedge
  simp only [subtourCrossEdge] at hsym
  rw [Sym2.eq_iff] at hsym
  rcases hsym with hdirect | hswap
  · apply Prod.ext
    · apply Fin.ext
      have hpos := σ.injective hdirect.1
      simpa using congrArg Fin.val hpos
    · apply Fin.ext
      have hpos := σ.injective hdirect.2
      have hval := congrArg Fin.val hpos
      simp at hval
      omega
  · have hpos := σ.injective hswap.1
    have hval := congrArg Fin.val hpos
    simp at hval
    omega

/-- Every cross edge has cut-incidence value one for the block shore. -/
private lemma subtourCrossEdge_cutValue
    {n p : ℕ} (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (i : Fin p) (j : Fin (n - p)) :
    completeGraphCutIncidenceVector S (subtourCrossEdge hp σ i j) = 1 := by
  -- The block chart puts the left endpoint in `S` and the right endpoint outside it.
  unfold subtourCrossEdge
  rw [completeGraphCutIncidenceVector_apply_pair]
  have hi : σ (subtourLeftPosition hp i) ∈ S := (hσ _).2 (by simp)
  have hj : σ (subtourRightPosition hp j) ∉ S := by
    rw [hσ]
    simp
  simp [hi, hj]

/-- A block of size at least two has a first position. -/
private lemma subtourFirstPosition_lt {m : ℕ} (hm : 2 ≤ m) : 0 < m := by
  omega

/-- A block of size at least two has a final position. -/
private lemma subtourLastPosition_lt {m : ℕ} (hm : 2 ≤ m) : m - 1 < m := by
  omega

/-- Successor indices in `Fin (m - 1)` give positions in `Fin m`. -/
private lemma subtourNonzeroPosition_lt
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) : i.1 + 1 < m := by
  omega

/-- The first position of a nontrivial block. -/
private def subtourFirstPosition {m : ℕ} (hm : 2 ≤ m) : Fin m :=
  ⟨0, subtourFirstPosition_lt hm⟩

/-- The final position of a nontrivial block. -/
private def subtourLastPosition {m : ℕ} (hm : 2 ≤ m) : Fin m :=
  ⟨m - 1, subtourLastPosition_lt hm⟩

/-- The nonzero block position indexed by `i : Fin (m - 1)`. -/
private def subtourNonzeroPosition
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) : Fin m :=
  ⟨i.1 + 1, subtourNonzeroPosition_lt hm i⟩

/-- The first block position has value zero. -/
@[simp] private lemma subtourFirstPosition_val
    {m : ℕ} (hm : 2 ≤ m) : (subtourFirstPosition hm : ℕ) = 0 := by
  -- This is the defining value of the first position.
  rfl

/-- The last block position has value `m - 1`. -/
@[simp] private lemma subtourLastPosition_val
    {m : ℕ} (hm : 2 ≤ m) : (subtourLastPosition hm : ℕ) = m - 1 := by
  -- This is the defining value of the last position.
  rfl

/-- The nonzero block position indexed by `i` has value `i + 1`. -/
@[simp] private lemma subtourNonzeroPosition_val
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) :
    (subtourNonzeroPosition hm i : ℕ) = i.1 + 1 := by
  -- This is the defining value of the successor position.
  rfl

/-- The first block position is distinct from every nonzero position. -/
@[simp] private lemma subtourFirstPosition_ne_nonzero
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) :
    subtourFirstPosition hm ≠ subtourNonzeroPosition hm i := by
  -- Their natural-number values are respectively zero and a successor.
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- Every nonzero block position is distinct from the first position. -/
@[simp] private lemma subtourNonzeroPosition_ne_first
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) :
    subtourNonzeroPosition hm i ≠ subtourFirstPosition hm :=
  (subtourFirstPosition_ne_nonzero hm i).symm

/-- The nonzero-position chart is injective. -/
private lemma subtourNonzeroPosition_injective
    {m : ℕ} (hm : 2 ≤ m) : Function.Injective (subtourNonzeroPosition hm) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  simp at hval
  omega

/-- Equality of nonzero block positions is equality of their indices. -/
@[simp] private lemma subtourNonzeroPosition_eq_iff
    {m : ℕ} (hm : 2 ≤ m) (i j : Fin (m - 1)) :
    subtourNonzeroPosition hm i = subtourNonzeroPosition hm j ↔ i = j :=
  (subtourNonzeroPosition_injective hm).eq_iff

/-- Reversal exchanges the first and last positions of a nontrivial
block. -/
@[simp] private lemma subtourFirstPosition_rev
    {m : ℕ} (hm : 2 ≤ m) :
    (subtourFirstPosition hm).rev = subtourLastPosition hm := by
  -- Compare the explicit values of the two positions.
  apply Fin.ext
  simp [Fin.val_rev]

/-- Reversal exchanges the last and first positions of a nontrivial
block. -/
@[simp] private lemma subtourLastPosition_rev
    {m : ℕ} (hm : 2 ≤ m) :
    (subtourLastPosition hm).rev = subtourFirstPosition hm := by
  -- Compare the explicit values of the two positions.
  apply Fin.ext
  simp [Fin.val_rev]
  omega

/-- The upper shore-size bound leaves at least two vertices in the
complement block. -/
private lemma subtourRightBlock_two_le
    {n p : ℕ} (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2) : 2 ≤ n - p := by
  omega

/-- Swap the last position of a block with a prescribed nonzero
position, while fixing the first position. -/
private def subtourEndpointPerm
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) : Equiv.Perm (Fin m) :=
  Equiv.swap (subtourLastPosition hm) (subtourNonzeroPosition hm i)

/-- `subtourEndpointPerm` fixes the first block position. -/
@[simp] private lemma subtourEndpointPerm_apply_zero
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) :
    subtourEndpointPerm hm i (subtourFirstPosition hm) = subtourFirstPosition hm := by
  -- Both positions swapped by the permutation are nonzero.
  have hlast : subtourFirstPosition hm ≠ subtourLastPosition hm := by
    intro h
    have hval := congrArg Fin.val h
    simp [subtourFirstPosition, subtourLastPosition] at hval
    omega
  have hnonzero : subtourFirstPosition hm ≠ subtourNonzeroPosition hm i := by
    intro h
    have hval := congrArg Fin.val h
    simp [subtourFirstPosition, subtourNonzeroPosition] at hval
  exact Equiv.swap_apply_of_ne_of_ne hlast hnonzero

/-- `subtourEndpointPerm` sends the last block position to the prescribed
nonzero position. -/
@[simp] private lemma subtourEndpointPerm_apply_last
    {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 1)) :
    subtourEndpointPerm hm i (subtourLastPosition hm) = subtourNonzeroPosition hm i := by
  -- This is the defining left endpoint of the transposition.
  exact Equiv.swap_apply_left _ _

/-- Every endpoint of a left internal edge lies in the shore. -/
private lemma mem_shore_of_mem_subtourLeftEdge
    {n p : ℕ} (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (e : complete_graph_edges p) {v : Fin n}
    (hv : v ∈ ((subtourLeftEdge hp σ e : complete_graph_edges n) : Sym2 (Fin n))) :
    v ∈ S := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
      simp only [subtourLeftEdge, Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact (hσ _).2 (by simp)
      · exact (hσ _).2 (by simp)

/-- Every endpoint of a right internal edge lies outside the shore. -/
private lemma not_mem_shore_of_mem_subtourRightEdge
    {n p : ℕ} (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (e : complete_graph_edges (n - p)) {v : Fin n}
    (hv : v ∈ ((subtourRightEdge hp σ e : complete_graph_edges n) : Sym2 (Fin n))) :
    v ∉ S := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
      simp only [subtourRightEdge, Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · rw [hσ]
        simp
      · rw [hσ]
        simp

/-- A local left path edge becomes the corresponding global path edge
of the block tour. -/
private lemma subtourLeftEdge_pathEdge
    {n p : ℕ} (hpUpper : p ≤ n - 2) (σ : Equiv.Perm (Fin n))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) (k : Fin (p - 1)) :
    subtourLeftEdge (by omega) σ (path_edge_of_index ρ₁ k) =
      path_edge_of_index (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
        ⟨k.1, by omega⟩ := by
  -- Both sides are the unordered pair at local consecutive positions `k,k+1`.
  have hkSucc : k.1 + 1 < p := by
    have hk := k.2
    omega
  apply Subtype.ext
  change
    Sym2.map (fun i ↦ σ (subtourLeftPosition (by omega) i))
        (s(ρ₁ (⟨k.1, by omega⟩ : Fin p), ρ₁ ⟨k.1 + 1, hkSucc⟩)) =
      s(subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨k.1, by omega⟩,
        subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨k.1 + 1, by omega⟩)
  have hleft : (⟨k.1, by omega⟩ : Fin n) =
      subtourLeftPosition (by omega) (⟨k.1, by omega⟩ : Fin p) := by
    ext
    simp
  have hright : (⟨k.1 + 1, by omega⟩ : Fin n) =
      subtourLeftPosition (by omega) ⟨k.1 + 1, hkSucc⟩ := by
    ext
    simp
  rw [Sym2.map_mk, Sym2.eq_iff]
  left
  constructor
  · calc
      σ (subtourLeftPosition (by omega) (ρ₁ ⟨k.1, by omega⟩)) =
          subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
            (subtourLeftPosition (by omega) ⟨k.1, by omega⟩) :=
        (subtourBlockTourPerm_apply_left (by omega) σ ρ₁ ρ₂ _).symm
      _ = subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨k.1, by omega⟩ := by rw [hleft]
  · calc
      σ (subtourLeftPosition (by omega) (ρ₁ ⟨k.1 + 1, hkSucc⟩)) =
          subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
            (subtourLeftPosition (by omega) ⟨k.1 + 1, hkSucc⟩) :=
        (subtourBlockTourPerm_apply_left (by omega) σ ρ₁ ρ₂ _).symm
      _ = subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨k.1 + 1, by omega⟩ := by rw [hright]

/-- A local right path edge becomes the offset global path edge of the
block tour. -/
private lemma subtourRightEdge_pathEdge
    {n p : ℕ} (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (σ : Equiv.Perm (Fin n))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p)))
    (k : Fin ((n - p) - 1)) :
    subtourRightEdge (by omega) σ (path_edge_of_index ρ₂ k) =
      path_edge_of_index (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
        ⟨p + k.1, by omega⟩ := by
  -- Offset by `p`; the two consecutive right-block positions remain consecutive globally.
  have hq : 2 ≤ n - p := by omega
  have hkSucc : k.1 + 1 < n - p := by
    have hk := k.2
    omega
  apply Subtype.ext
  change
    Sym2.map (fun i ↦ σ (subtourRightPosition (by omega) i))
        (s(ρ₂ (⟨k.1, by omega⟩ : Fin (n - p)), ρ₂ ⟨k.1 + 1, hkSucc⟩)) =
      s(subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨p + k.1, by omega⟩,
        subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨p + k.1 + 1, by omega⟩)
  have hleft : (⟨p + k.1, by omega⟩ : Fin n) =
      subtourRightPosition (by omega) (⟨k.1, by omega⟩ : Fin (n - p)) := by
    ext
    simp
  have hright : (⟨p + k.1 + 1, by omega⟩ : Fin n) =
      subtourRightPosition (by omega) ⟨k.1 + 1, hkSucc⟩ := by
    ext
    simp [Nat.add_assoc]
  rw [Sym2.map_mk, Sym2.eq_iff]
  left
  constructor
  · calc
      σ (subtourRightPosition (by omega) (ρ₂ ⟨k.1, by omega⟩)) =
          subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
            (subtourRightPosition (by omega) ⟨k.1, by omega⟩) :=
        (subtourBlockTourPerm_apply_right (by omega) σ ρ₁ ρ₂ _).symm
      _ = subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨p + k.1, by omega⟩ := by rw [hleft]
  · calc
      σ (subtourRightPosition (by omega) (ρ₂ ⟨k.1 + 1, hkSucc⟩)) =
          subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
            (subtourRightPosition (by omega) ⟨k.1 + 1, hkSucc⟩) :=
        (subtourBlockTourPerm_apply_right (by omega) σ ρ₁ ρ₂ _).symm
      _ = subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ ⟨p + k.1 + 1, by omega⟩ := by rw [hright]

/-- The unique path edge between the two blocks is the edge joining the
last left endpoint to the first right endpoint. -/
private lemma subtourBlockTour_boundaryEdge
    {n p : ℕ} (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (σ : Equiv.Perm (Fin n))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p))) :
    path_edge_of_index (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
        ⟨p - 1, by omega⟩ =
      subtourCrossEdge (by omega) σ (ρ₁ (subtourLastPosition hpLower))
        (ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper))) := by
  -- Identify the two path endpoints through the block chart, then use endpoint extensionality.
  let τ := subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
  apply Subtype.ext
  apply Sym2.ext
  intro v
  have hleft : (⟨p - 1, by omega⟩ : Fin n) =
      subtourLeftPosition (by omega) (subtourLastPosition hpLower) := by
    ext
    simp
  have hright : (⟨p, by omega⟩ : Fin n) =
      subtourRightPosition (by omega)
        (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper)) := by
    ext
    simp
  have hleftEval : τ ⟨p - 1, by omega⟩ =
      σ (subtourLeftPosition (by omega) (ρ₁ (subtourLastPosition hpLower))) := by
    rw [hleft]
    exact subtourBlockTourPerm_apply_left (by omega) σ ρ₁ ρ₂ _
  have hrightEval : τ ⟨p, by omega⟩ =
      σ (subtourRightPosition (by omega)
        (ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper)))) := by
    rw [hright]
    exact subtourBlockTourPerm_apply_right (by omega) σ ρ₁ ρ₂ _
  have hrightEval' : τ ⟨p - 1 + 1, by omega⟩ =
      σ (subtourRightPosition (by omega)
        (ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper)))) := by
    have hpos : (⟨p - 1 + 1, by omega⟩ : Fin n) = ⟨p, by omega⟩ := by
      apply Fin.ext
      exact Nat.sub_add_cancel (by omega)
    rw [hpos, hrightEval]
  rw [mem_pathEdgeOfIndex_iff]
  unfold subtourCrossEdge
  simp only [Sym2.mem_iff]
  rw [hleftEval, hrightEval']

/-- The closing edge of a block tour joins the first left endpoint to the
last right endpoint. -/
private lemma subtourBlockTour_closingEdge
    {m p : ℕ} (hpLower : 2 ≤ p) (hpUpper : p ≤ m + 2 - 2)
    (σ : Equiv.Perm (Fin (m + 2)))
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (m + 2 - p))) :
    hamiltonian_tour_closing_edge (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) =
      subtourCrossEdge (by omega) σ (ρ₁ (subtourFirstPosition hpLower))
        (ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper))) := by
  -- The first and last global positions are the first left and last right block positions.
  apply Subtype.ext
  change
      s(subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ 0,
        subtourBlockTourPerm (by omega) σ ρ₁ ρ₂ (hamiltonian_tour_last_position m)) =
      s(σ (subtourLeftPosition (by omega) (ρ₁ (subtourFirstPosition hpLower))),
        σ (subtourRightPosition (by omega)
          (ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper)))))
  have hfirst : (0 : Fin (m + 2)) =
      subtourLeftPosition (by omega) (subtourFirstPosition hpLower) := by
    ext
    simp
  have hlast : hamiltonian_tour_last_position m =
      subtourRightPosition (by omega)
        (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper)) := by
    ext
    simp [hamiltonian_tour_last_position]
    omega
  rw [Sym2.eq_iff]
  left
  constructor
  · rw [hfirst, subtourBlockTourPerm_apply_left]
  · rw [hlast, subtourBlockTourPerm_apply_right]

/-- A cross edge belongs to a block tour exactly when it is one of the
two connector edges. -/
private lemma subtourCrossEdge_mem_blockTour_iff
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p)))
    (i : Fin p) (j : Fin (n - p)) :
    subtourCrossEdge (by omega) σ i j ∈
        hamiltonian_tour_edge_finset (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) ↔
      subtourCrossEdge (by omega) σ i j =
          subtourCrossEdge (by omega) σ (ρ₁ (subtourLastPosition hpLower))
            (ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper))) ∨
        subtourCrossEdge (by omega) σ i j =
          subtourCrossEdge (by omega) σ (ρ₁ (subtourFirstPosition hpLower))
            (ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper))) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm] at hm
  subst n
  let τ := subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
  have hτ : ∀ t : Fin (m + 2), τ t ∈ S ↔ (t : ℕ) < p :=
    subtourBlockTourPerm_mem_iff (by omega) S σ hσ ρ₁ ρ₂
  rw [hamiltonian_tour_edge_finset, Finset.mem_insert]
  constructor
  · rintro (hclosing | hpath)
    · right
      exact hclosing.trans
        (subtourBlockTour_closingEdge hpLower hpUpper σ ρ₁ ρ₂)
    · rw [hamiltonian_path_edge_finset, Finset.mem_image] at hpath
      rcases hpath with ⟨k, hkU, hk⟩
      have hkCut : completeGraphCutIncidenceVector S (path_edge_of_index τ k) = 1 := by
        rw [hk]
        exact subtourCrossEdge_cutValue (by omega) S σ hσ i j
      rw [cutIncidenceVector_pathEdgeOfIndex_of_initialSegment S p τ hτ] at hkCut
      have hkBoundary : k.1 = p - 1 := by
        by_cases hkp : k.1 < p
        · by_cases hkSucc : k.1 + 1 < p
          · simp [hkp, hkSucc] at hkCut
          · omega
        · simp [hkp] at hkCut
          omega
      have hkEq : k = (⟨p - 1, by omega⟩ : Fin (m + 2 - 1)) := Fin.ext hkBoundary
      rw [hkEq] at hk
      left
      exact hk.symm.trans (subtourBlockTour_boundaryEdge hpLower hpUpper σ ρ₁ ρ₂)
  · rintro (hboundary | hclosing)
    · right
      rw [hamiltonian_path_edge_finset, Finset.mem_image]
      refine ⟨(⟨p - 1, by omega⟩ : Fin (m + 2 - 1)), Finset.mem_univ _, ?_⟩
      exact (subtourBlockTour_boundaryEdge hpLower hpUpper σ ρ₁ ρ₂).trans hboundary.symm
    · left
      exact hclosing.trans
        (subtourBlockTour_closingEdge hpLower hpUpper σ ρ₁ ρ₂).symm

/-- The cross coordinate of a block-tour incidence vector is the
indicator of its two connector pairs. -/
private lemma subtourBlockTour_crossCoordinate
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p)))
    (i : Fin p) (j : Fin (n - p)) :
    hamiltonian_tour_incidence_vector (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
        (subtourCrossEdge (by omega) σ i j) =
      if (i, j) = (ρ₁ (subtourLastPosition hpLower),
            ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper))) ∨
          (i, j) = (ρ₁ (subtourFirstPosition hpLower),
            ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper))) then 1 else 0 := by
  -- Reduce tour membership to the two connector edges, then use injectivity of the cross chart.
  rw [hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge,
    subtourCrossEdge_mem_blockTour_iff hn hpLower hpUpper S σ hσ]
  let f : Fin p × Fin (n - p) → complete_graph_edges n :=
    fun z ↦ subtourCrossEdge (by omega) σ z.1 z.2
  have hinj : Function.Injective f := subtourCrossEdge_injective (by omega) σ
  have hconditions :
      (subtourCrossEdge (by omega) σ i j =
            subtourCrossEdge (by omega) σ (ρ₁ (subtourLastPosition hpLower))
              (ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper))) ∨
          subtourCrossEdge (by omega) σ i j =
            subtourCrossEdge (by omega) σ (ρ₁ (subtourFirstPosition hpLower))
              (ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper)))) ↔
        ((i, j) = (ρ₁ (subtourLastPosition hpLower),
              ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper))) ∨
          (i, j) = (ρ₁ (subtourFirstPosition hpLower),
              ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper)))) := by
    constructor
    · rintro (h | h)
      · left
        apply hinj
        simpa [f] using h
      · right
        apply hinj
        simpa [f] using h
    · rintro (h | h)
      · left
        simpa [f] using congrArg f h
      · right
        simpa [f] using congrArg f h
  rw [hconditions]
  by_cases h :
      (i, j) = (ρ₁ (subtourLastPosition hpLower),
            ρ₂ (subtourFirstPosition (subtourRightBlock_two_le hpLower hpUpper))) ∨
        (i, j) = (ρ₁ (subtourFirstPosition hpLower),
            ρ₂ (subtourLastPosition (subtourRightBlock_two_le hpLower hpUpper)))
  · simp
  · simp

/-- Reversing the position order of a Hamiltonian path preserves its
edge-incidence vector. -/
private lemma hamiltonianPathIncidence_reverse
    {n : ℕ} (hn : 2 ≤ n) (ρ : Equiv.Perm (Fin n)) :
    hamiltonian_path_incidence_vector (Fin.revPerm.trans ρ) =
      hamiltonian_path_incidence_vector ρ := by
  have hedge (k : Fin (n - 1)) :
      path_edge_of_index (Fin.revPerm.trans ρ) k.rev = path_edge_of_index ρ k := by
    -- Compare endpoint membership, using the public path-edge interface to avoid unfolding its
    -- private position wrappers.
    apply Subtype.ext
    apply Sym2.ext
    intro v
    rw [mem_pathEdgeOfIndex_iff, mem_pathEdgeOfIndex_iff]
    have hleft :
        (Fin.revPerm.trans ρ) ⟨k.rev.1, by omega⟩ = ρ ⟨k.1 + 1, by omega⟩ := by
      apply congrArg ρ
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hright :
        (Fin.revPerm.trans ρ) ⟨k.rev.1 + 1, by omega⟩ = ρ ⟨k.1, by omega⟩ := by
      apply congrArg ρ
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hleft, hright]
    tauto
  funext e
  simp only [hamiltonian_path_incidence_vector]
  congr 1
  apply propext
  simp only [hamiltonian_path_edge_finset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.rev, ?_⟩
    -- Normalize the double reversal before composing with the membership witness.
    calc
      path_edge_of_index ρ k.rev =
          path_edge_of_index (Fin.revPerm.trans ρ) k := by
            simpa using (hedge k.rev).symm
      _ = e := hk
  · rintro ⟨k, hk⟩
    refine ⟨k.rev, ?_⟩
    calc
      path_edge_of_index (Fin.revPerm.trans ρ) k.rev =
          path_edge_of_index ρ k := hedge k
      _ = e := hk

/-- Restricting a block tour to its first shore recovers the first
Hamiltonian-path incidence vector. -/
private lemma subtourBlockTour_leftCoordinate
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p)))
    (e : complete_graph_edges p) :
    hamiltonian_tour_incidence_vector (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
        (subtourLeftEdge (by omega) σ e) =
      hamiltonian_path_incidence_vector ρ₁ e := by
  let τ := subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
  have hiff : subtourLeftEdge (by omega) σ e ∈ hamiltonian_tour_edge_finset τ ↔
      e ∈ hamiltonian_path_edge_finset ρ₁ := by
    constructor
    · intro htour
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [Nat.add_comm] at hm
      subst n
      simp only [hamiltonian_tour_edge_finset, Finset.mem_insert] at htour
      rcases htour with hclose | hpath
      · have hlastEdge :
            τ (hamiltonian_tour_last_position m) ∈
              ((subtourLeftEdge (by omega) σ e : complete_graph_edges (m + 2)) :
                Sym2 (Fin (m + 2))) := by
          rw [hclose]
          simp [hamiltonian_tour_closing_edge, Sym2.mem_iff]
        have hlastS := mem_shore_of_mem_subtourLeftEdge (by omega) S σ hσ e hlastEdge
        have hlt := (subtourBlockTourPerm_mem_iff (by omega) S σ hσ ρ₁ ρ₂ _).1 hlastS
        simp [hamiltonian_tour_last_position] at hlt
        omega
      · rw [hamiltonian_path_edge_finset, Finset.mem_image] at hpath
        rcases hpath with ⟨k, hkU, hk⟩
        have hrightEdge :
            τ ⟨k.1 + 1, by omega⟩ ∈
              ((subtourLeftEdge (by omega) σ e : complete_graph_edges (m + 2)) :
                Sym2 (Fin (m + 2))) := by
          rw [← hk]
          exact (mem_pathEdgeOfIndex_iff _ τ k).2 (Or.inr rfl)
        have hrightS := mem_shore_of_mem_subtourLeftEdge (by omega) S σ hσ e hrightEdge
        have hklt :=
          (subtourBlockTourPerm_mem_iff (by omega) S σ hσ ρ₁ ρ₂ _).1 hrightS
        have hkSuccLt : k.1 + 1 < p := by
          simpa using hklt
        let k' : Fin (p - 1) := ⟨k.1, by omega⟩
        have hedge : e = path_edge_of_index ρ₁ k' := by
          apply subtourLeftEdge_injective (by omega) σ
          calc
            subtourLeftEdge (by omega) σ e = path_edge_of_index τ k := hk.symm
            _ = subtourLeftEdge (by omega) σ (path_edge_of_index ρ₁ k') := by
              symm
              simpa [τ, k'] using subtourLeftEdge_pathEdge hpUpper σ ρ₁ ρ₂ k'
        rw [hamiltonian_path_edge_finset, Finset.mem_image]
        exact ⟨k', Finset.mem_univ _, hedge.symm⟩
    · intro hpath
      rw [hamiltonian_path_edge_finset, Finset.mem_image] at hpath
      rcases hpath with ⟨k, hkU, hk⟩
      have hglobal : subtourLeftEdge (by omega) σ e ∈
          hamiltonian_path_edge_finset τ := by
        rw [hamiltonian_path_edge_finset, Finset.mem_image]
        refine ⟨(⟨k.1, by omega⟩ : Fin (n - 1)), Finset.mem_univ _, ?_⟩
        rw [← hk]
        exact (subtourLeftEdge_pathEdge hpUpper σ ρ₁ ρ₂ k).symm
      exact hamiltonianPathEdge_mem_tour (by omega) τ hglobal
  -- Compare the two indicator functions propositionally, avoiding decidable-instance transport.
  by_cases hpath : e ∈ hamiltonian_path_edge_finset ρ₁
  · have htour := hiff.2 hpath
    have htour' : subtourLeftEdge (by omega) σ e ∈
        hamiltonian_tour_edge_finset (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) := by
      simpa [τ] using htour
    simp [hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge,
      hamiltonian_path_incidence_vector, htour', hpath]
  · have htour : subtourLeftEdge (by omega) σ e ∉
        hamiltonian_tour_edge_finset τ := fun h ↦ hpath (hiff.1 h)
    have htour' : subtourLeftEdge (by omega) σ e ∉
        hamiltonian_tour_edge_finset (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) := by
      simpa [τ] using htour
    simp [hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge,
      hamiltonian_path_incidence_vector, htour', hpath]

/-- Restricting a block tour to its second shore recovers the second
Hamiltonian-path incidence vector. -/
private lemma subtourBlockTour_rightCoordinate
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (ρ₁ : Equiv.Perm (Fin p)) (ρ₂ : Equiv.Perm (Fin (n - p)))
    (e : complete_graph_edges (n - p)) :
    hamiltonian_tour_incidence_vector (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
        (subtourRightEdge (by omega) σ e) =
      hamiltonian_path_incidence_vector ρ₂ e := by
  let τ := subtourBlockTourPerm (by omega) σ ρ₁ ρ₂
  have hiff : subtourRightEdge (by omega) σ e ∈ hamiltonian_tour_edge_finset τ ↔
      e ∈ hamiltonian_path_edge_finset ρ₂ := by
    constructor
    · intro htour
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [Nat.add_comm] at hm
      subst n
      simp only [hamiltonian_tour_edge_finset, Finset.mem_insert] at htour
      rcases htour with hclose | hpath
      · have hfirstEdge : τ 0 ∈
            ((subtourRightEdge (by omega) σ e : complete_graph_edges (m + 2)) :
              Sym2 (Fin (m + 2))) := by
          rw [hclose]
          simp [hamiltonian_tour_closing_edge, Sym2.mem_iff]
        have hfirstNot := not_mem_shore_of_mem_subtourRightEdge
          (by omega) S σ hσ e hfirstEdge
        have hzeroLt : (0 : ℕ) < p := by omega
        have hfirstMem : τ 0 ∈ S :=
          (subtourBlockTourPerm_mem_iff (by omega) S σ hσ ρ₁ ρ₂ 0).2 hzeroLt
        exact (hfirstNot hfirstMem).elim
      · rw [hamiltonian_path_edge_finset, Finset.mem_image] at hpath
        rcases hpath with ⟨k, hkU, hk⟩
        have hleftEdge : τ ⟨k.1, by omega⟩ ∈
            ((subtourRightEdge (by omega) σ e : complete_graph_edges (m + 2)) :
              Sym2 (Fin (m + 2))) := by
          rw [← hk]
          exact (mem_pathEdgeOfIndex_iff _ τ k).2 (Or.inl rfl)
        have hleftNot := not_mem_shore_of_mem_subtourRightEdge
          (by omega) S σ hσ e hleftEdge
        have hkge : p ≤ k.1 := by
          by_contra h
          have hkltP : k.1 < p := by omega
          exact hleftNot
            ((subtourBlockTourPerm_mem_iff (by omega) S σ hσ ρ₁ ρ₂ _).2 hkltP)
        let k' : Fin ((m + 2 - p) - 1) := ⟨k.1 - p, by omega⟩
        have hedge : e = path_edge_of_index ρ₂ k' := by
          apply subtourRightEdge_injective (by omega) σ
          calc
            subtourRightEdge (by omega) σ e = path_edge_of_index τ k := hk.symm
            _ = subtourRightEdge (by omega) σ (path_edge_of_index ρ₂ k') := by
              symm
              simpa [τ, k', Nat.add_sub_of_le hkge] using
                subtourRightEdge_pathEdge hpLower hpUpper σ ρ₁ ρ₂ k'
        rw [hamiltonian_path_edge_finset, Finset.mem_image]
        exact ⟨k', Finset.mem_univ _, hedge.symm⟩
    · intro hpath
      rw [hamiltonian_path_edge_finset, Finset.mem_image] at hpath
      rcases hpath with ⟨k, hkU, hk⟩
      have hglobal : subtourRightEdge (by omega) σ e ∈
          hamiltonian_path_edge_finset τ := by
        rw [hamiltonian_path_edge_finset, Finset.mem_image]
        refine ⟨(⟨p + k.1, by omega⟩ : Fin (n - 1)), Finset.mem_univ _, ?_⟩
        rw [← hk]
        exact (subtourRightEdge_pathEdge hpLower hpUpper σ ρ₁ ρ₂ k).symm
      exact hamiltonianPathEdge_mem_tour (by omega) τ hglobal
  -- Compare the two indicator functions propositionally, avoiding decidable-instance transport.
  by_cases hpath : e ∈ hamiltonian_path_edge_finset ρ₂
  · have htour := hiff.2 hpath
    have htour' : subtourRightEdge (by omega) σ e ∈
        hamiltonian_tour_edge_finset (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) := by
      simpa [τ] using htour
    simp [hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge,
      hamiltonian_path_incidence_vector, htour', hpath]
  · have htour : subtourRightEdge (by omega) σ e ∉
        hamiltonian_tour_edge_finset τ := fun h ↦ hpath (hiff.1 h)
    have htour' : subtourRightEdge (by omega) σ e ∉
        hamiltonian_tour_edge_finset (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) := by
      simpa [τ] using htour
    simp [hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge,
      hamiltonian_path_incidence_vector, htour', hpath]

/-- Every left-shore coordinate-sum basis difference occurs in the
range of internal restriction on the tight-face direction. -/
private lemma subtourLeftBasisDifference_mem_internalRange
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (e : complete_graph_edges p) :
    (Pi.basisFun ℝ (complete_graph_edges p) e -
          Pi.basisFun ℝ (complete_graph_edges p) (reference_edge p hpLower), 0) ∈
      LinearMap.range
        ((subtourInternalRestriction (by omega) σ).domRestrict
          (affineSpan ℝ (subtourFace n S)).direction) := by
  obtain ⟨ρ, τ, hdiff⟩ := reference_edge_difference_vertex_witness p hpLower e
  let xρ := hamiltonian_tour_incidence_vector
    (subtourBlockTourPerm (by omega) σ ρ (Equiv.refl (Fin (n - p))))
  let xτ := hamiltonian_tour_incidence_vector
    (subtourBlockTourPerm (by omega) σ τ (Equiv.refl (Fin (n - p))))
  have hxρ : xρ ∈ affineSpan ℝ (subtourFace n S) := by
    exact subset_affineSpan ℝ _
      (subtourBlockTour_mem_face hn hpLower hpUpper S σ hσ ρ (Equiv.refl _))
  have hxτ : xτ ∈ affineSpan ℝ (subtourFace n S) := by
    exact subset_affineSpan ℝ _
      (subtourBlockTour_mem_face hn hpLower hpUpper S σ hσ τ (Equiv.refl _))
  have hv : xρ - xτ ∈ (affineSpan ℝ (subtourFace n S)).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxρ hxτ
  refine ⟨⟨xρ - xτ, hv⟩, ?_⟩
  -- The coordinate specification sends the face-direction witness to the desired left basis
  -- difference, while its unchanged right path cancels.
  apply Prod.ext
  · funext d
    change (xρ - xτ) (subtourLeftEdge (by omega) σ d) =
      (Pi.basisFun ℝ (complete_graph_edges p) e -
        Pi.basisFun ℝ (complete_graph_edges p) (reference_edge p hpLower)) d
    simp only [xρ, xτ]
    rw [Pi.sub_apply, subtourBlockTour_leftCoordinate hn hpLower hpUpper S σ hσ,
      subtourBlockTour_leftCoordinate hn hpLower hpUpper S σ hσ]
    exact congrFun hdiff d
  · funext d
    change (xρ - xτ) (subtourRightEdge (by omega) σ d) = 0
    simp only [xρ, xτ]
    rw [Pi.sub_apply, subtourBlockTour_rightCoordinate hn hpLower hpUpper S σ hσ,
      subtourBlockTour_rightCoordinate hn hpLower hpUpper S σ hσ]
    simp

/-- Every right-shore coordinate-sum basis difference occurs in the
range of internal restriction on the tight-face direction. -/
private lemma subtourRightBasisDifference_mem_internalRange
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (e : complete_graph_edges (n - p)) :
    (0, Pi.basisFun ℝ (complete_graph_edges (n - p)) e -
          Pi.basisFun ℝ (complete_graph_edges (n - p))
            (reference_edge (n - p) (by omega))) ∈
      LinearMap.range
        ((subtourInternalRestriction (by omega) σ).domRestrict
          (affineSpan ℝ (subtourFace n S)).direction) := by
  have hq : 2 ≤ n - p := by omega
  obtain ⟨ρ, τ, hdiff⟩ := reference_edge_difference_vertex_witness (n - p) hq e
  let xρ := hamiltonian_tour_incidence_vector
    (subtourBlockTourPerm (by omega) σ (Equiv.refl (Fin p)) ρ)
  let xτ := hamiltonian_tour_incidence_vector
    (subtourBlockTourPerm (by omega) σ (Equiv.refl (Fin p)) τ)
  have hxρ : xρ ∈ affineSpan ℝ (subtourFace n S) := by
    exact subset_affineSpan ℝ _
      (subtourBlockTour_mem_face hn hpLower hpUpper S σ hσ (Equiv.refl _) ρ)
  have hxτ : xτ ∈ affineSpan ℝ (subtourFace n S) := by
    exact subset_affineSpan ℝ _
      (subtourBlockTour_mem_face hn hpLower hpUpper S σ hσ (Equiv.refl _) τ)
  have hv : xρ - xτ ∈ (affineSpan ℝ (subtourFace n S)).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxρ hxτ
  refine ⟨⟨xρ - xτ, hv⟩, ?_⟩
  -- This time the left path is fixed and the right coordinate records the path witness.
  apply Prod.ext
  · funext d
    change (xρ - xτ) (subtourLeftEdge (by omega) σ d) = 0
    simp only [xρ, xτ]
    rw [Pi.sub_apply, subtourBlockTour_leftCoordinate hn hpLower hpUpper S σ hσ,
      subtourBlockTour_leftCoordinate hn hpLower hpUpper S σ hσ]
    simp
  · funext d
    change (xρ - xτ) (subtourRightEdge (by omega) σ d) =
      (Pi.basisFun ℝ (complete_graph_edges (n - p)) e -
        Pi.basisFun ℝ (complete_graph_edges (n - p)) (reference_edge (n - p) hq)) d
    simp only [xρ, xτ]
    rw [Pi.sub_apply, subtourBlockTour_rightCoordinate hn hpLower hpUpper S σ hσ,
      subtourBlockTour_rightCoordinate hn hpLower hpUpper S σ hσ]
    exact congrFun hdiff d

/-- The product of the two
internal zero-sum coordinate spaces lies in the range of restriction from the tight face. -/
private lemma subtourInternalDirections_le_range
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (hp : p ≤ n)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p) :
    (LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges p)).sumCoords).prod
        (LinearMap.ker
          (Pi.basisFun ℝ (complete_graph_edges (n - p))).sumCoords) ≤
      LinearMap.range
        ((subtourInternalRestriction hp σ).domRestrict
          (affineSpan ℝ (subtourFace n S)).direction) := by
  have hqLower : 2 ≤ n - p := by omega
  let Rng := LinearMap.range
    ((subtourInternalRestriction hp σ).domRestrict
      (affineSpan ℝ (subtourFace n S)).direction)
  intro x hx
  have hxLeft : x.1 ∈
      LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges p)).sumCoords :=
    (Submodule.mem_prod.mp hx).1
  have hxRight : x.2 ∈
      LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges (n - p))).sumCoords :=
    (Submodule.mem_prod.mp hx).2
  rw [sum_zero_submodule_eq_span_reference_differences
    (complete_graph_edges p) (reference_edge p hpLower)] at hxLeft
  rw [sum_zero_submodule_eq_span_reference_differences
    (complete_graph_edges (n - p)) (reference_edge (n - p) hqLower)] at hxRight
  have hleftSpan :
      ∀ y ∈ Submodule.span ℝ (Set.range fun e : complete_graph_edges p ↦
          Pi.basisFun ℝ (complete_graph_edges p) e -
            Pi.basisFun ℝ (complete_graph_edges p) (reference_edge p hpLower)),
        (y, 0) ∈ Rng := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨e, rfl⟩
      exact subtourLeftBasisDifference_mem_internalRange hn hpLower hpUpper S σ hσ e
    · exact Rng.zero_mem
    · intro u v _ _ hu hv
      simpa using Rng.add_mem hu hv
    · intro a u _ hu
      simpa using Rng.smul_mem a hu
  have hrightSpan :
      ∀ y ∈ Submodule.span ℝ (Set.range fun e : complete_graph_edges (n - p) ↦
          Pi.basisFun ℝ (complete_graph_edges (n - p)) e -
            Pi.basisFun ℝ (complete_graph_edges (n - p)) (reference_edge (n - p) hqLower)),
        (0, y) ∈ Rng := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨e, rfl⟩
      exact subtourRightBasisDifference_mem_internalRange hn hpLower hpUpper S σ hσ e
    · exact Rng.zero_mem
    · intro u v _ _ hu hv
      simpa using Rng.add_mem hu hv
    · intro a u _ hu
      simpa using Rng.smul_mem a hu
  have hleft := hleftSpan x.1 hxLeft
  have hright := hrightSpan x.2 hxRight
  -- Adding the two coordinate-axis witnesses gives the required pair.
  change x ∈ Rng
  simpa using Rng.add_mem hleft hright

/-- Reversing the left block of an endpoint-controlled block tour gives
an anchored cross-rectangle direction. -/
private def subtourCrossRectangleDirection
    {n p : ℕ} (hp : p ≤ n) (hpLower : 2 ≤ p) (hqLower : 2 ≤ n - p)
    (σ : Equiv.Perm (Fin n))
    (z : Fin (p - 1) × Fin (n - p - 1)) : complete_graph_edges n → ℝ :=
  let ρ₁ := subtourEndpointPerm hpLower z.1
  let ρ₂ := subtourEndpointPerm hqLower z.2
  hamiltonian_tour_incidence_vector (subtourBlockTourPerm hp σ ρ₁ ρ₂) -
    hamiltonian_tour_incidence_vector
      (subtourBlockTourPerm hp σ (Fin.revPerm.trans ρ₁) ρ₂)

/-- Every anchored cross rectangle is a direction of the tight subtour
face. -/
private lemma subtourCrossRectangleDirection_mem_faceDirection
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (z : Fin (p - 1) × Fin (n - p - 1)) :
    subtourCrossRectangleDirection (by omega) hpLower
        (subtourRightBlock_two_le hpLower hpUpper) σ z ∈
      (affineSpan ℝ (subtourFace n S)).direction := by
  let ρ₁ := subtourEndpointPerm hpLower z.1
  let ρ₂ := subtourEndpointPerm (subtourRightBlock_two_le hpLower hpUpper) z.2
  let x := hamiltonian_tour_incidence_vector
    (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂)
  let y := hamiltonian_tour_incidence_vector
    (subtourBlockTourPerm (by omega) σ (Fin.revPerm.trans ρ₁) ρ₂)
  have hx : x ∈ affineSpan ℝ (subtourFace n S) := by
    exact subset_affineSpan ℝ _
      (subtourBlockTour_mem_face hn hpLower hpUpper S σ hσ ρ₁ ρ₂)
  have hy : y ∈ affineSpan ℝ (subtourFace n S) := by
    exact subset_affineSpan ℝ _
      (subtourBlockTour_mem_face hn hpLower hpUpper S σ hσ
        (Fin.revPerm.trans ρ₁) ρ₂)
  -- The difference of the two tight tour vertices lies in the face direction.
  simpa [subtourCrossRectangleDirection, ρ₁, ρ₂, x, y, vsub_eq_sub] using
    AffineSubspace.vsub_mem_direction hx hy

/-- Cross rectangles vanish after restricting to the two internal shore
graphs. -/
private lemma subtourInternalRestriction_crossRectangle_eq_zero
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (z : Fin (p - 1) × Fin (n - p - 1)) :
    subtourInternalRestriction (p := p) (by omega) σ
        (subtourCrossRectangleDirection (by omega) hpLower
          (subtourRightBlock_two_le hpLower hpUpper) σ z) = 0 := by
  let ρ₁ := subtourEndpointPerm hpLower z.1
  let ρ₂ := subtourEndpointPerm (subtourRightBlock_two_le hpLower hpUpper) z.2
  apply Prod.ext
  · funext e
    change
      (hamiltonian_tour_incidence_vector (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) -
          hamiltonian_tour_incidence_vector
            (subtourBlockTourPerm (by omega) σ (Fin.revPerm.trans ρ₁) ρ₂))
          (subtourLeftEdge (p := p) (by omega) σ e) = 0
    rw [Pi.sub_apply,
      subtourBlockTour_leftCoordinate (p := p) hn hpLower hpUpper S σ hσ,
      subtourBlockTour_leftCoordinate (p := p) hn hpLower hpUpper S σ hσ,
      hamiltonianPathIncidence_reverse hpLower ρ₁]
    simp
  · funext e
    change
      (hamiltonian_tour_incidence_vector (subtourBlockTourPerm (by omega) σ ρ₁ ρ₂) -
          hamiltonian_tour_incidence_vector
            (subtourBlockTourPerm (by omega) σ (Fin.revPerm.trans ρ₁) ρ₂))
          (subtourRightEdge (p := p) (by omega) σ e) = 0
    rw [Pi.sub_apply,
      subtourBlockTour_rightCoordinate (p := p) hn hpLower hpUpper S σ hσ,
      subtourBlockTour_rightCoordinate (p := p) hn hpLower hpUpper S σ hσ]
    simp

/-- Evaluating an anchored cross rectangle at a variable-variable cross
edge recovers its index coefficient. -/
private lemma subtourCrossRectangleDirection_apply
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (z k : Fin (p - 1) × Fin (n - p - 1)) :
    subtourCrossRectangleDirection (by omega) hpLower
        (subtourRightBlock_two_le hpLower hpUpper) σ z
        (subtourCrossEdge (by omega) σ
          (subtourNonzeroPosition hpLower k.1)
          (subtourNonzeroPosition (subtourRightBlock_two_le hpLower hpUpper) k.2)) =
      if k = z then -1 else 0 := by
  let hqLower := subtourRightBlock_two_le hpLower hpUpper
  let ρ₁ := subtourEndpointPerm hpLower z.1
  let ρ₂ := subtourEndpointPerm hqLower z.2
  simp only [subtourCrossRectangleDirection, Pi.sub_apply]
  rw [subtourBlockTour_crossCoordinate hn hpLower hpUpper S σ hσ,
    subtourBlockTour_crossCoordinate hn hpLower hpUpper S σ hσ]
  -- The unreversed tour avoids variable-variable cross edges; the reversed tour contains exactly
  -- the coordinate indexed by `z`.
  simp [Equiv.trans_apply, Fin.revPerm_apply, Prod.ext_iff]
  split_ifs <;> norm_num

/-- The anchored cross-rectangle directions are linearly independent. -/
private lemma subtourCrossRectangleDirection_linearIndependent
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p) :
    LinearIndependent ℝ
      (fun z : Fin (p - 1) × Fin (n - p - 1) ↦
        subtourCrossRectangleDirection (by omega) hpLower
          (subtourRightBlock_two_le hpLower hpUpper) σ z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum z
  have hcoord := congrArg
    (fun x : complete_graph_edges n → ℝ ↦
      x (subtourCrossEdge (by omega) σ
        (subtourNonzeroPosition hpLower z.1)
        (subtourNonzeroPosition (subtourRightBlock_two_le hpLower hpUpper) z.2))) hsum
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hcoord
  simp_rw [subtourCrossRectangleDirection_apply hn hpLower hpUpper S σ hσ] at hcoord
  simpa using neg_eq_zero.mp (by simpa using hcoord)

/-- An anchored cross rectangle,
regarded as a vector in the tight-face direction. -/
private def subtourCrossRectangleFaceDirection
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (z : Fin (p - 1) × Fin (n - p - 1)) :
    (affineSpan ℝ (subtourFace n S)).direction :=
  ⟨subtourCrossRectangleDirection hp hpLower
      (subtourRightBlock_two_le hpLower hpUpper) σ z,
    subtourCrossRectangleDirection_mem_faceDirection hn hpLower hpUpper S σ hσ z⟩

/-- A cross-rectangle face
direction belongs to the kernel of internal-coordinate restriction. -/
private lemma subtourCrossRectangleFaceDirection_mem_internalKernel
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (z : Fin (p - 1) × Fin (n - p - 1)) :
    subtourCrossRectangleFaceDirection hn hpLower hpUpper hp S σ hσ z ∈
      LinearMap.ker
        ((subtourInternalRestriction hp σ).domRestrict
          (affineSpan ℝ (subtourFace n S)).direction) := by
  -- The kernel equation is exactly the previously established internal-coordinate vanishing.
  exact subtourInternalRestriction_crossRectangle_eq_zero
    hn hpLower hpUpper S σ hσ z

/-- An anchored cross rectangle as
an element of the internal-restriction kernel. -/
private def subtourCrossRectangleKernelDirection
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p)
    (z : Fin (p - 1) × Fin (n - p - 1)) :
    LinearMap.ker
      ((subtourInternalRestriction hp σ).domRestrict
        (affineSpan ℝ (subtourFace n S)).direction) :=
  ⟨subtourCrossRectangleFaceDirection hn hpLower hpUpper hp S σ hσ z,
    subtourCrossRectangleFaceDirection_mem_internalKernel
      hn hpLower hpUpper hp S σ hσ z⟩

/-- The anchored cross rectangles
remain linearly independent inside the internal-restriction kernel. -/
private lemma subtourCrossRectangleKernelDirection_linearIndependent
    {n p : ℕ} (hn : 4 ≤ n) (hpLower : 2 ≤ p) (hpUpper : p ≤ n - 2)
    (hp : p ≤ n) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < p) :
    LinearIndependent ℝ
      (subtourCrossRectangleKernelDirection hn hpLower hpUpper hp S σ hσ) := by
  let inclusion :
      LinearMap.ker
          ((subtourInternalRestriction hp σ).domRestrict
            (affineSpan ℝ (subtourFace n S)).direction) →ₗ[ℝ]
        (complete_graph_edges n → ℝ) :=
    (affineSpan ℝ (subtourFace n S)).direction.subtype.comp
      (LinearMap.ker
        ((subtourInternalRestriction hp σ).domRestrict
          (affineSpan ℝ (subtourFace n S)).direction)).subtype
  apply LinearIndependent.of_comp inclusion
  -- Forgetting the two subtypes recovers the already independent ambient rectangle family.
  simpa [inclusion, Function.comp_def, subtourCrossRectangleKernelDirection,
    subtourCrossRectangleFaceDirection] using
      subtourCrossRectangleDirection_linearIndependent hn hpLower hpUpper S σ hσ

/-- The two internal path
dimensions and the cross-rectangle dimension add to the TSP facet dimension. -/
private lemma subtourDimensionArithmetic
    (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (Nat.choose p 2 - 1 + (Nat.choose q 2 - 1)) +
        (p - 1) * (q - 1) + 1 =
      Nat.choose (p + q) 2 - (p + q) := by
  have hpChoosePos : 0 < Nat.choose p 2 := Nat.choose_pos hp
  have hqChoosePos : 0 < Nat.choose q 2 := Nat.choose_pos hq
  have hpChooseSplit : Nat.choose p 2 - 1 + 1 = Nat.choose p 2 := by omega
  have hqChooseSplit : Nat.choose q 2 - 1 + 1 = Nat.choose q 2 := by omega
  have hpSplit : p - 1 + 1 = p := by omega
  have hqSplit : q - 1 + 1 = q := by omega
  have hprod :
      p * q = (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1 := by
    calc
      p * q = ((p - 1) + 1) * ((q - 1) + 1) := by rw [hpSplit, hqSplit]
      _ = (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1 := by ring
  have hchoose :
      Nat.choose (p + q) 2 = Nat.choose p 2 + p * q + Nat.choose q 2 := by
    -- Vandermonde leaves the three rank-two terms in antidiagonal order.
    rw [Nat.add_choose_eq]
    norm_num [Finset.antidiagonal]
    ring
  -- Expand the three positive predecessors and use Vandermonde's identity at rank two.
  omega

/-- The scaled four-edge exchange is an ambient TSP direction on which
the subtour cut functional evaluates to one. -/
private lemma subtourCut_existsNormalizingDirection
    {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n))
    (hS_lower : 2 ≤ S.card) (hS_upper : S.card ≤ n - 2) :
    ∃ w : complete_graph_edges n → ℝ,
      w ∈ (affineSpan ℝ (travelingSalesmanPolytope n)).direction ∧
        (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S) w = 1 := by
  classical
  obtain ⟨a, b, i, j, ha, hb, hab, hi, hj, hij⟩ :=
    exists_two_vertices_on_each_shore S hS_lower hS_upper
  have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
  have haj : a ≠ j := fun h ↦ hj (h ▸ ha)
  have hbi : b ≠ i := fun h ↦ hi (h ▸ hb)
  have hbj : b ≠ j := fun h ↦ hj (h ▸ hb)
  let eab : complete_graph_edges n := subtourEdge a b hab
  let eij : complete_graph_edges n := subtourEdge i j hij
  let eai : complete_graph_edges n := subtourEdge a i hai
  let ebj : complete_graph_edges n := subtourEdge b j hbj
  let w : complete_graph_edges n → ℝ :=
    Pi.single eai (1 / 2 : ℝ) + Pi.single ebj (1 / 2 : ℝ) -
      Pi.single eab (1 / 2 : ℝ) - Pi.single eij (1 / 2 : ℝ)
  have hwIncident :
      ∀ z : Fin n,
        ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) z).map
            completeGraphEdgeEquiv.symm.toEmbedding).sum w = 0 := by
    intro z
    let I :=
      (incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) z).map
        completeGraphEdgeEquiv.symm.toEmbedding
    have heaiSum : I.sum (Pi.single eai (1 / 2 : ℝ)) =
        if z ∈ (eai : Sym2 (Fin n)) then (1 / 2 : ℝ) else 0 := by
      exact CompleteGraphEdges.incident_sum_single z eai (1 / 2)
    have hebjSum : I.sum (Pi.single ebj (1 / 2 : ℝ)) =
        if z ∈ (ebj : Sym2 (Fin n)) then (1 / 2 : ℝ) else 0 := by
      exact CompleteGraphEdges.incident_sum_single z ebj (1 / 2)
    have heabSum : I.sum (Pi.single eab (1 / 2 : ℝ)) =
        if z ∈ (eab : Sym2 (Fin n)) then (1 / 2 : ℝ) else 0 := by
      exact CompleteGraphEdges.incident_sum_single z eab (1 / 2)
    have heijSum : I.sum (Pi.single eij (1 / 2 : ℝ)) =
        if z ∈ (eij : Sym2 (Fin n)) then (1 / 2 : ℝ) else 0 := by
      exact CompleteGraphEdges.incident_sum_single z eij (1 / 2)
    -- Each of the four anchor vertices sees one positive and one negative half-edge.
    change I.sum w = 0
    rw [show I.sum w =
        I.sum (Pi.single eai (1 / 2 : ℝ)) + I.sum (Pi.single ebj (1 / 2 : ℝ)) -
          I.sum (Pi.single eab (1 / 2 : ℝ)) - I.sum (Pi.single eij (1 / 2 : ℝ)) by
      simp [w, Finset.sum_add_distrib, Finset.sum_sub_distrib]]
    rw [heaiSum, hebjSum, heabSum, heijSum]
    by_cases hza : z = a
    · subst z
      simp [eab, eij, eai, ebj, mem_subtourEdge_iff, hab, hai, haj]
    by_cases hzb : z = b
    · subst z
      simp [eab, eij, eai, ebj, mem_subtourEdge_iff, hbi, hbj, hza]
    by_cases hzi : z = i
    · subst z
      simp [eab, eij, eai, ebj, mem_subtourEdge_iff, hij, hza, hzb]
    by_cases hzj : z = j
    · subst z
      simp [eab, eij, eai, ebj, mem_subtourEdge_iff, hza, hzb, hzi]
    · simp [eab, eij, eai, ebj, mem_subtourEdge_iff, hza, hzb, hzi, hzj]
  let x₀ : complete_graph_edges n → ℝ :=
    hamiltonian_tour_incidence_vector (Equiv.refl (Fin n))
  have hx₀Poly : x₀ ∈ travelingSalesmanPolytope n := by
    -- The identity tour is one of the convex-hull generators.
    rw [travelingSalesmanPolytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self (Equiv.refl (Fin n)))
  have hx₀Aff : x₀ ∈ affineSpan ℝ (travelingSalesmanPolytope n) :=
    subset_affineSpan ℝ _ hx₀Poly
  have hspan :
      (affineSpan ℝ (travelingSalesmanPolytope n) : Set (complete_graph_edges n → ℝ)) =
        travelingSalesmanDegreeConstraintSet n := by
    simpa using affineSpan_travelingSalesmanPolytope_eq_degreeConstraintSet n (by omega)
  have hx₀Degree : x₀ ∈ travelingSalesmanDegreeConstraintSet n := by
    rw [← hspan]
    exact hx₀Aff
  have hx₀wDegree : x₀ + w ∈ travelingSalesmanDegreeConstraintSet n :=
    travelingSalesmanDegreeConstraintSet_add_mem_of_incident_sum_zero hx₀Degree hwIncident
  have hx₀wAff : x₀ + w ∈ affineSpan ℝ (travelingSalesmanPolytope n) := by
    have hx₀wSet : x₀ + w ∈
        (affineSpan ℝ (travelingSalesmanPolytope n) :
          Set (complete_graph_edges n → ℝ)) := by
      rw [hspan]
      exact hx₀wDegree
    exact hx₀wSet
  have hwDirection : w ∈ (affineSpan ℝ (travelingSalesmanPolytope n)).direction := by
    have hvsub := AffineSubspace.vsub_mem_direction hx₀wAff hx₀Aff
    simpa [vsub_eq_sub] using hvsub
  have heab : completeGraphCutIncidenceVector S eab = 0 := by
    simp [eab, subtourEdge, completeGraphCutIncidenceVector_apply_pair, ha, hb]
  have heij : completeGraphCutIncidenceVector S eij = 0 := by
    simp [eij, subtourEdge, completeGraphCutIncidenceVector_apply_pair, hi, hj]
  have heai : completeGraphCutIncidenceVector S eai = 1 := by
    simp [eai, subtourEdge, completeGraphCutIncidenceVector_apply_pair, ha, hi]
  have hebj : completeGraphCutIncidenceVector S ebj = 1 := by
    simp [ebj, subtourEdge, completeGraphCutIncidenceVector_apply_pair, hb, hj]
  have hwEval : (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S) w = 1 := by
    -- Only the two crossing coordinates contribute to the cut dot product.
    rw [dotProductEquiv_apply_apply]
    calc
      completeGraphCutIncidenceVector S ⬝ᵥ w =
          completeGraphCutIncidenceVector S ⬝ᵥ Pi.single eai (1 / 2 : ℝ) +
            completeGraphCutIncidenceVector S ⬝ᵥ Pi.single ebj (1 / 2 : ℝ) -
              completeGraphCutIncidenceVector S ⬝ᵥ Pi.single eab (1 / 2 : ℝ) -
                completeGraphCutIncidenceVector S ⬝ᵥ Pi.single eij (1 / 2 : ℝ) := by
            simp [w, dotProduct_add, dotProduct_sub]
      _ = completeGraphCutIncidenceVector S eai * (1 / 2 : ℝ) +
            completeGraphCutIncidenceVector S ebj * (1 / 2 : ℝ) -
              completeGraphCutIncidenceVector S eab * (1 / 2 : ℝ) -
                completeGraphCutIncidenceVector S eij * (1 / 2 : ℝ) := by
            rw [dotProduct_single, dotProduct_single, dotProduct_single, dotProduct_single]
      _ = 1 := by rw [heab, heij, heai, hebj]; norm_num
  exact ⟨w, hwDirection, hwEval⟩

/-- For `n ≥ 4`, a shore with size between `2` and `n - 2` defines a nonempty exposed
facet of relative affine codimension one in the traveling salesman polytope. -/
theorem subtourFace_isFacet
    {n : ℕ}
    (hn : 4 ≤ n)
    (S : Finset (Fin n))
    (hS_lower : 2 ≤ S.card)
    (hS_upper : S.card ≤ n - 2) :
    IsFacetOf (travelingSalesmanPolytope n) (subtourFace n S) := by
  have hface : (subtourFace n S).Nonempty := by
    obtain ⟨π, hπ⟩ := exists_subtour_block_order S
    let σ : Equiv.Perm (Fin n) := π.symm
    have hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < S.card := by
      intro t
      simpa [σ] using hπ (σ t)
    have hpoly : hamiltonian_tour_incidence_vector σ ∈ travelingSalesmanPolytope n := by
      -- The block-ordered tour is one of the convex-hull generators.
      rw [travelingSalesmanPolytope_eq_convexHull]
      exact subset_convexHull ℝ _ (Set.mem_range_self σ)
    have hcut : subtourValue S (hamiltonian_tour_incidence_vector σ) = 2 := by
      rw [subtourValue_eq_dotProduct]
      exact blockOrderedTour_cutValue_eq_two S S.card σ hn hS_lower hS_upper hσ
    exact ⟨hamiltonian_tour_incidence_vector σ, hpoly, hcut⟩
  have hvalid :
      is_valid_inequality (travelingSalesmanPolytope n) (-completeGraphCutIncidenceVector S) (-2) := by
    rw [is_valid_inequality_iff]
    intro x hx
    let H : Set (complete_graph_edges n → ℝ) :=
      {y | 2 ≤ dotProduct (completeGraphCutIncidenceVector S) y}
    have hHconvex : Convex ℝ H := by
      let L : (complete_graph_edges n → ℝ) →ₗ[ℝ] ℝ :=
        (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S)
      have hH : H = L ⁻¹' Set.Ici (2 : ℝ) := by
        ext y
        simp [H, L]
      rw [hH]
      exact (convex_Ici (2 : ℝ)).linear_preimage L
    have hpoly : travelingSalesmanPolytope n ⊆ H := by
      rw [travelingSalesmanPolytope_eq_convexHull]
      refine convexHull_min ?_ hHconvex
      rintro y ⟨σ, rfl⟩
      -- Every generating tour has at least the two boundary edges proved above.
      exact two_le_tour_cutValue hn S hS_lower hS_upper σ
    have hge : 2 ≤ dotProduct (completeGraphCutIncidenceVector S) x := hpoly hx
    simpa [dotProduct_neg] using neg_le_neg hge
  have hfinrank :
      Module.finrank ℝ (affineSpan ℝ (subtourFace n S)).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ (travelingSalesmanPolytope n)).direction := by
    let D : Submodule ℝ (complete_graph_edges n → ℝ) :=
      (affineSpan ℝ (travelingSalesmanPolytope n)).direction
    let L : (complete_graph_edges n → ℝ) →ₗ[ℝ] ℝ :=
      (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector S)
    have hdir_le :
        (affineSpan ℝ (subtourFace n S)).direction ≤
          D ⊓ LinearMap.ker L := by
      -- The already-normalized face equation supplies the ambient and kernel inclusions.
      simpa [D, L] using subtourFaceDirection_le_ambientInfCutKernel S hface
    have hnormalizing :
        ∃ w : complete_graph_edges n → ℝ, w ∈ D ∧ L w = 1 := by
      -- The sparse four-edge exchange supplies the required transverse direction.
      simpa [D, L] using
        subtourCut_existsNormalizingDirection hn S hS_lower hS_upper
    obtain ⟨w, hwD, hwL⟩ := hnormalizing
    have hkernel_codim :
        Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
      -- A transverse ambient direction makes the restricted cut kernel codimension one.
      exact submodule_finrank_inf_ker_add_one_of_eval_one D L hwD hwL
    have hupper :
        Module.finrank ℝ (affineSpan ℝ (subtourFace n S)).direction + 1 ≤
          Module.finrank ℝ ↥D := by
      have hmono :
          Module.finrank ℝ (affineSpan ℝ (subtourFace n S)).direction ≤
            Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) :=
        Submodule.finrank_mono hdir_le
      omega
    have hlower :
        Module.finrank ℝ ↥D ≤
          Module.finrank ℝ (affineSpan ℝ (subtourFace n S)).direction + 1 := by
      obtain ⟨π, hπ⟩ := exists_subtour_block_order S
      let σ : Equiv.Perm (Fin n) := π.symm
      have hσ : ∀ t : Fin n, σ t ∈ S ↔ (t : ℕ) < S.card := by
        intro t
        simpa [σ] using hπ (σ t)
      have hp : S.card ≤ n := by omega
      have hqLower : 2 ≤ n - S.card := by omega
      let Kleft : Submodule ℝ (complete_graph_edges S.card → ℝ) :=
        LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges S.card)).sumCoords
      let Kright : Submodule ℝ (complete_graph_edges (n - S.card) → ℝ) :=
        LinearMap.ker
          (Pi.basisFun ℝ (complete_graph_edges (n - S.card))).sumCoords
      let R :=
        (subtourInternalRestriction hp σ).domRestrict
          (affineSpan ℝ (subtourFace n S)).direction
      have hinternal : Kleft.prod Kright ≤ LinearMap.range R := by
        -- The two independent path-direction blocks are realized by tight block-tour differences.
        simpa [Kleft, Kright, R] using
          subtourInternalDirections_le_range hn hS_lower hS_upper hp S σ hσ
      have hKleftEq :
          Kleft = (affineSpan ℝ (hamiltonian_path_polytope S.card)).direction := by
        apply le_antisymm
        · simpa [Kleft] using
            sumCoords_ker_le_hamiltonian_path_direction S.card hS_lower
        · simpa [Kleft] using
            hamiltonian_path_polytope_direction_le_sumCoords_ker S.card
      have hKrightEq :
          Kright =
            (affineSpan ℝ (hamiltonian_path_polytope (n - S.card))).direction := by
        apply le_antisymm
        · simpa [Kright] using
            sumCoords_ker_le_hamiltonian_path_direction (n - S.card) hqLower
        · simpa [Kright] using
            hamiltonian_path_polytope_direction_le_sumCoords_ker (n - S.card)
      have hKleftFinrank :
          Module.finrank ℝ Kleft = Nat.choose S.card 2 - 1 := by
        rw [hKleftEq]
        exact hamiltonian_path_polytope_finrank_direction_affineSpan S.card
      have hKrightFinrank :
          Module.finrank ℝ Kright = Nat.choose (n - S.card) 2 - 1 := by
        rw [hKrightEq]
        exact hamiltonian_path_polytope_finrank_direction_affineSpan (n - S.card)
      have hinternalFinrank :
          Nat.choose S.card 2 - 1 + (Nat.choose (n - S.card) 2 - 1) ≤
            Module.finrank ℝ (LinearMap.range R) := by
        calc
          Nat.choose S.card 2 - 1 + (Nat.choose (n - S.card) 2 - 1) =
              Module.finrank ℝ ↥(Kleft.prod Kright) := by
                rw [finrank_submoduleProd, hKleftFinrank, hKrightFinrank]
          _ ≤ Module.finrank ℝ (LinearMap.range R) :=
            Submodule.finrank_mono hinternal
      have hcrossIndependent :
          LinearIndependent ℝ
            (subtourCrossRectangleKernelDirection
              hn hS_lower hS_upper hp S σ hσ) := by
        exact subtourCrossRectangleKernelDirection_linearIndependent
          hn hS_lower hS_upper hp S σ hσ
      have hkernelFinrank :
          (S.card - 1) * (n - S.card - 1) ≤
            Module.finrank ℝ (LinearMap.ker R) := by
        have hcard := hcrossIndependent.fintype_card_le_finrank
        simpa [R] using hcard
      have hrankNullity :
          Module.finrank ℝ (LinearMap.range R) +
              Module.finrank ℝ (LinearMap.ker R) =
            Module.finrank ℝ
              (affineSpan ℝ (subtourFace n S)).direction := by
        simpa [R] using LinearMap.finrank_range_add_finrank_ker R
      have hfaceLower :
          (Nat.choose S.card 2 - 1 + (Nat.choose (n - S.card) 2 - 1)) +
              (S.card - 1) * (n - S.card - 1) ≤
            Module.finrank ℝ
              (affineSpan ℝ (subtourFace n S)).direction := by
        calc
          (Nat.choose S.card 2 - 1 + (Nat.choose (n - S.card) 2 - 1)) +
                (S.card - 1) * (n - S.card - 1) ≤
              Module.finrank ℝ (LinearMap.range R) +
                Module.finrank ℝ (LinearMap.ker R) :=
            Nat.add_le_add hinternalFinrank hkernelFinrank
          _ = Module.finrank ℝ
                (affineSpan ℝ (subtourFace n S)).direction := hrankNullity
      have hDfinrank : Module.finrank ℝ ↥D = Nat.choose n 2 - n := by
        simpa [D] using
          finrank_direction_affineSpan_travelingSalesmanPolytope n (by omega)
      have hsum : S.card + (n - S.card) = n := Nat.add_sub_of_le hp
      have harithmetic := subtourDimensionArithmetic
        S.card (n - S.card) hS_lower hqLower
      rw [hsum] at harithmetic
      -- Rank-nullity combines the internal path directions with all cross rectangles.
      rw [hDfinrank]
      calc
        Nat.choose n 2 - n =
            (Nat.choose S.card 2 - 1 + (Nat.choose (n - S.card) 2 - 1)) +
              (S.card - 1) * (n - S.card - 1) + 1 := harithmetic.symm
        _ ≤ Module.finrank ℝ
              (affineSpan ℝ (subtourFace n S)).direction + 1 :=
          Nat.add_le_add_right hfaceLower 1
    -- The independent-family lower bound meets the cut-kernel upper bound.
    simpa [D] using Nat.le_antisymm hupper hlower
  -- The remaining assembly is now independent of the concrete tour constructions.
  exact subtourEliminationFace_isFacetOf_of_finrank S hface hvalid hfinrank

/-- A subtour face for a shore with size between `2` and `n - 2` remains a facet after
reindexing to the canonical `Fin` edge coordinates, for `n ≥ 4`. -/
lemma reindexed_subtourFace_isFacet
    {n : ℕ}
    (hn : 4 ≤ n)
    (S : Finset (Fin n))
    (hS_lower : 2 ≤ S.card)
    (hS_upper : S.card ≤ n - 2) :
    IsFacetOf (reindexed n)
      ((LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (complete_graph_edges n))).symm ''
        subtourFace n S) := by
  let e :
      (complete_graph_edges n → ℝ) ≃L[ℝ] (Fin (Fintype.card (complete_graph_edges n)) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ
      (Fintype.equivFin (complete_graph_edges n))).symm.toContinuousLinearEquiv
  have hfacet_native : IsFacetOf (travelingSalesmanPolytope n) (subtourFace n S) :=
    subtourFace_isFacet hn S hS_lower hS_upper
  -- Transport the facet through the coordinate equivalence.
  simpa [reindexed, e] using
    (isFacetOf_image_continuousLinearEquiv e).1 hfacet_native

end TravelingSalesmanPolytope
