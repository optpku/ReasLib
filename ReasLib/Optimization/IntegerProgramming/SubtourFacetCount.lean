module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Optimization.IntegerProgramming.SubtourFacets
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Set.Card
import ReasLib.Analysis.Convex.PolytopeFaces
import ReasLib.Data.Fin.Split
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.LinearAlgebra.Dual.Kernel
import ReasLib.Optimization.IntegerProgramming.CutPolytope
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting subtour facets

For the complete graph on `2k + 1` vertices, with `k ≥ 2`, select shores by
adjoining a fixed root to each `k`-subset of the other `2k` vertices. The
resulting subtour facets are distinct, including after reindexing the edge
coordinates. This gives the central binomial coefficient `choose (2k) k` as
a lower bound on the number of facets of the traveling salesman polytope.
-/

open SimpleGraph
open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace TravelingSalesmanPolytope

/-- The rooted odd subset family has cardinality `Nat.centralBinom k`. -/
private lemma rootedOddSubsetFamily_card (k : ℕ) :
    Nat.centralBinom k =
      ((Finset.univ.powersetCard k).image (Fin.rootedSubsetEmbedding (2 * k))).card := by
  calc
    Nat.centralBinom k = ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).card := by
      simp [Nat.centralBinom]
    _ = ((Finset.univ.powersetCard k).image (Fin.rootedSubsetEmbedding (2 * k))).card := by
      symm
      exact Finset.card_image_of_injective _ (Fin.rootedSubsetEmbedding (2 * k)).injective

/-- On rooted embeddings, the root-edge cut values recover source
membership. -/
private lemma cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge
    (k : ℕ) (U : Finset (Fin (2 * k))) (u : Fin (2 * k)) :
    completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) (CompleteGraphCut.rootEdge u) =
      if u ∈ U then 0 else 1 := by
  -- Evaluate the cut indicator on the edge from the distinguished root to `u.succ`.
  rw [CompleteGraphCut.rootEdge,
    completeGraphCutIncidenceVector_apply_pair (Fin.rootedSubsetEmbedding (2 * k) U) 0 u.succ (CompleteGraphCut.rootEdge_not_diag u)]
  have hroot : (0 : Fin (2 * k + 1)) ∈ Fin.rootedSubsetEmbedding (2 * k) U := by
    simp [Fin.rootedSubsetEmbedding]
  by_cases hu : u ∈ U
  · -- If `u` belongs to the source subset, the root edge stays inside the rooted side of the cut.
    have hsucc : u.succ ∈ Fin.rootedSubsetEmbedding (2 * k) U :=
      (Fin.succ_mem_rootedSubsetEmbedding_iff (2 * k) U u).2 hu
    simp [hroot, hsucc, hu]
  · -- Otherwise the root edge crosses the cut exactly once.
    have hsucc : u.succ ∉ Fin.rootedSubsetEmbedding (2 * k) U := by
      simpa [Fin.succ_mem_rootedSubsetEmbedding_iff (2 * k) U u] using hu
    simp [hroot, hsucc, hu]

/-- The cut-incidence vector of a rooted embedding determines the source
subset. -/
private lemma rootedOddSubsetEmbedding_eq_of_cutIncidenceVector_eq
    (k : ℕ) {U V : Finset (Fin (2 * k))}
    (hcut :
      completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) =
        completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V)) :
    U = V := by
  ext u
  -- Compare the two cut vectors on the root edge adjacent to `u`.
  have hroot :
      completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) (CompleteGraphCut.rootEdge u) =
        completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge u) := by
    simpa using
      congrArg (fun x : complete_graph_edges (2 * k + 1) → ℝ ↦ x (CompleteGraphCut.rootEdge u)) hcut
  rw [cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge,
    cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge] at hroot
  by_cases hu : u ∈ U <;> by_cases hv : u ∈ V <;> simp [hu, hv] at hroot ⊢

/-- The four-edge probe isolates one root-edge coordinate while
preserving every degree equation. -/
private def rootEdgeProbe
    {k : ℕ} (u p q : Fin (2 * k)) (huq : u ≠ q) (hpq : p ≠ q) :
    complete_graph_edges (2 * k + 1) → ℝ :=
  Pi.single (CompleteGraphCut.rootEdge u) 1 - Pi.single (CompleteGraphCut.rootEdge p) 1
    - Pi.single (CompleteGraphCut.succPairEdge u q huq) 1 + Pi.single (CompleteGraphCut.succPairEdge p q hpq) 1

/-- Every vertex sees zero total probe contribution, so the probe preserves
the degree equations of the odd traveling salesman affine slice. -/
private lemma incidentEdgeSum_rootEdgeProbe_eq_zero
    {k : ℕ} (u p q : Fin (2 * k)) (huq : u ≠ q) (hpq : p ≠ q)
    (i : Fin (2 * k + 1)) :
    ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin (2 * k + 1))) i).map
        completeGraphEdgeEquiv.symm.toEmbedding).sum (rootEdgeProbe u p q huq hpq) = 0 := by
  let I :
      Finset (complete_graph_edges (2 * k + 1)) :=
    (incidentEdgeFinset (SimpleGraph.completeGraph (Fin (2 * k + 1))) i).map
      completeGraphEdgeEquiv.symm.toEmbedding
  change I.sum (rootEdgeProbe u p q huq hpq) = 0
  have hrootu :
      I.sum (Pi.single (CompleteGraphCut.rootEdge u) 1) =
        if i ∈ ((CompleteGraphCut.rootEdge u : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) then
          (1 : ℝ)
        else 0 :=
    by
      simpa [I] using
        (CompleteGraphEdges.incident_sum_single i (CompleteGraphCut.rootEdge u) 1)
  have hrootp :
      I.sum (Pi.single (CompleteGraphCut.rootEdge p) 1) =
        if i ∈ ((CompleteGraphCut.rootEdge p : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) then
          (1 : ℝ)
        else 0 :=
    by
      simpa [I] using
        (CompleteGraphEdges.incident_sum_single i (CompleteGraphCut.rootEdge p) 1)
  have hpairu :
      I.sum (Pi.single (CompleteGraphCut.succPairEdge u q huq) 1) =
        if i ∈
            ((CompleteGraphCut.succPairEdge u q huq : complete_graph_edges (2 * k + 1)) :
              Sym2 (Fin (2 * k + 1))) then
          (1 : ℝ)
        else 0 :=
    by
      simpa [I] using
        (CompleteGraphEdges.incident_sum_single i (CompleteGraphCut.succPairEdge u q huq) 1)
  have hpairp :
      I.sum (Pi.single (CompleteGraphCut.succPairEdge p q hpq) 1) =
        if i ∈
            ((CompleteGraphCut.succPairEdge p q hpq : complete_graph_edges (2 * k + 1)) :
              Sym2 (Fin (2 * k + 1))) then
          (1 : ℝ)
        else 0 :=
    by
      simpa [I] using
        (CompleteGraphEdges.incident_sum_single i (CompleteGraphCut.succPairEdge p q hpq) 1)
  have hneg_rootp :
      I.sum (-Pi.single (CompleteGraphCut.rootEdge p) 1) =
        - (if i ∈ ((CompleteGraphCut.rootEdge p : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) then
            (1 : ℝ)
          else 0) := by
    simpa [Finset.sum_neg_distrib, Pi.neg_apply] using congrArg Neg.neg hrootp
  have hneg_pairu :
      I.sum (-Pi.single (CompleteGraphCut.succPairEdge u q huq) 1) =
        - (if i ∈
              ((CompleteGraphCut.succPairEdge u q huq : complete_graph_edges (2 * k + 1)) :
                Sym2 (Fin (2 * k + 1))) then
            (1 : ℝ)
          else 0) := by
    simpa [Finset.sum_neg_distrib, Pi.neg_apply] using congrArg Neg.neg hpairu
  -- Expand the four-edge probe into an additive sum of isolated basis contributions.
  calc
    I.sum (rootEdgeProbe u p q huq hpq)
        =
          I.sum (fun x ↦
            Pi.single (CompleteGraphCut.rootEdge u) 1 x + -Pi.single (CompleteGraphCut.rootEdge p) 1 x +
              (-Pi.single (CompleteGraphCut.succPairEdge u q huq) 1 x) +
                Pi.single (CompleteGraphCut.succPairEdge p q hpq) 1 x) := by
              simp [rootEdgeProbe, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
    _ = I.sum (Pi.single (CompleteGraphCut.rootEdge u) 1) +
          (I.sum (-Pi.single (CompleteGraphCut.rootEdge p) 1) +
            (I.sum (-Pi.single (CompleteGraphCut.succPairEdge u q huq) 1) +
              I.sum (Pi.single (CompleteGraphCut.succPairEdge p q hpq) 1))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [add_assoc]
    _ =
        (if i ∈ ((CompleteGraphCut.rootEdge u : complete_graph_edges (2 * k + 1)) : Sym2 (Fin (2 * k + 1))) then
            (1 : ℝ)
          else 0) +
          (- (if
                  i ∈ ((CompleteGraphCut.rootEdge p : complete_graph_edges (2 * k + 1)) :
                    Sym2 (Fin (2 * k + 1))) then
                (1 : ℝ)
              else 0) +
            (- (if
                    i ∈
                        ((CompleteGraphCut.succPairEdge u q huq : complete_graph_edges (2 * k + 1)) :
                          Sym2 (Fin (2 * k + 1))) then
                  (1 : ℝ)
                else 0) +
              (if
                  i ∈
                      ((CompleteGraphCut.succPairEdge p q hpq : complete_graph_edges (2 * k + 1)) :
                        Sym2 (Fin (2 * k + 1))) then
                (1 : ℝ)
              else 0))) := by
              rw [hrootu, hneg_rootp, hneg_pairu, hpairp]
  -- Split the vertex into the distinguished root or a successor vertex and use the endpoint API.
    _ = 0 := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [CompleteGraphCut.zero_mem_rootEdge, CompleteGraphCut.zero_not_mem_succPairEdge]
      · simp only [CompleteGraphCut.succ_mem_rootEdge_iff, CompleteGraphCut.succ_mem_succPairEdge_iff]
        by_cases hju : j = u
        · subst j
          by_cases hup : u = p
          · simp [hup]
          · simp [hup, huq]
        · by_cases hjp : j = p
          · subst j
            simp [hju, hpq]
          · by_cases hjq : j = q
            · subst j
              have hqu : q ≠ u := fun hqu' ↦ huq hqu'.symm
              have hqp : q ≠ p := fun hqp' ↦ hpq hqp'.symm
              simp [hqu, hqp]
            · simp [hju, hjp, hjq]

/-- The four-edge probe lies in the affine-hull direction of the odd TSP
polytope because it preserves all degree equations. -/
private lemma rootEdgeProbe_mem_affineHullDirection
    {k : ℕ} (u p q : Fin (2 * k)) (huq : u ≠ q) (hpq : p ≠ q) :
    rootEdgeProbe u p q huq hpq ∈
      (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction := by
  let n := 2 * k + 1
  let x0 : complete_graph_edges n → ℝ := hamiltonian_tour_incidence_vector (Equiv.refl (Fin n))
  have hcard : 2 ≤ 2 * k := by
    -- Distinct vertices `u` and `q` force the even block to contain at least two elements.
    have hu_lt : u.1 < 2 * k := u.2
    have hq_lt : q.1 < 2 * k := q.2
    have hval_ne : u.1 ≠ q.1 := by
      intro hval
      apply huq
      exact Fin.ext hval
    omega
  have hn : 3 ≤ n := by
    dsimp [n]
    omega
  have hx0_poly : x0 ∈ travelingSalesmanPolytope n := by
    -- The identity Hamiltonian tour is one of the convex-hull generators.
    rw [travelingSalesmanPolytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self (Equiv.refl (Fin n)))
  have hx0_aff : x0 ∈ affineSpan ℝ (travelingSalesmanPolytope n) := by
    -- Any tour vertex lies in the affine hull of the polytope.
    exact subset_affineSpan ℝ _ hx0_poly
  have hAffineEq :
      (affineSpan ℝ (travelingSalesmanPolytope n) : Set (complete_graph_edges n → ℝ)) =
        travelingSalesmanDegreeConstraintSet n := by
    simpa [n] using affineSpan_travelingSalesmanPolytope_eq_degreeConstraintSet n hn
  have hx0_degree : x0 ∈ travelingSalesmanDegreeConstraintSet n := by
    -- Transport the base tour vertex from the affine hull to the degree slice.
    rw [← hAffineEq]
    exact hx0_aff
  have htranslate_degree :
      x0 + rootEdgeProbe u p q huq hpq ∈ travelingSalesmanDegreeConstraintSet n := by
    -- Adding the probe preserves the degree equations.
    refine travelingSalesmanDegreeConstraintSet_add_mem_of_incident_sum_zero hx0_degree ?_
    intro i
    simpa [n] using incidentEdgeSum_rootEdgeProbe_eq_zero u p q huq hpq i
  have htranslate_aff :
      x0 + rootEdgeProbe u p q huq hpq ∈ affineSpan ℝ (travelingSalesmanPolytope n) := by
    -- Move the translated point back from the degree slice to the affine hull.
    change x0 + rootEdgeProbe u p q huq hpq ∈
      ((affineSpan ℝ (travelingSalesmanPolytope n) :
          AffineSubspace ℝ (complete_graph_edges n → ℝ)) : Set (complete_graph_edges n → ℝ))
    rw [hAffineEq]
    exact htranslate_degree
  -- Express the probe as the difference of two points in the affine hull.
  rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx0_aff]
  refine ⟨x0 + rootEdgeProbe u p q huq hpq, htranslate_aff, ?_⟩
  ext e
  simp [vsub_eq_sub]

/-- The cut vector evaluates on the probe by the corresponding four edge
coordinates, and the pair edges reduce to root-edge comparisons. -/
private lemma cutIncidenceVector_dot_rootEdgeProbe
    {k : ℕ} (W : Finset (Fin (2 * k + 1))) (u p q : Fin (2 * k))
    (huq : u ≠ q) (hpq : p ≠ q) :
    completeGraphCutIncidenceVector W ⬝ᵥ rootEdgeProbe u p q huq hpq =
      completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) - completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p)
        - (if completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge q) then 0 else 1)
        +
          (if completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge q) then 0
            else 1) := by
  -- Expand the sparse probe and rewrite the pair-edge coordinates through root-edge values.
  have hrootu :
      ∑ x, (if x = CompleteGraphCut.rootEdge u then completeGraphCutIncidenceVector W x else 0) =
        completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) := by
    simp
  have hrootp :
      ∑ x, (if x = CompleteGraphCut.rootEdge p then completeGraphCutIncidenceVector W x else 0) =
        completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) := by
    simp
  have hpairu :
      ∑ x, (if x = CompleteGraphCut.succPairEdge u q huq then completeGraphCutIncidenceVector W x else 0) =
        completeGraphCutIncidenceVector W (CompleteGraphCut.succPairEdge u q huq) := by
    simp
  have hpairp :
      ∑ x, (if x = CompleteGraphCut.succPairEdge p q hpq then completeGraphCutIncidenceVector W x else 0) =
        completeGraphCutIncidenceVector W (CompleteGraphCut.succPairEdge p q hpq) := by
    simp
  have hneg_rootp :
      ∑ x, (-(if x = CompleteGraphCut.rootEdge p then completeGraphCutIncidenceVector W x else 0 : ℝ)) =
        -completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) := by
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg hrootp
  have hneg_pairu :
      ∑ x, (-(if x = CompleteGraphCut.succPairEdge u q huq then completeGraphCutIncidenceVector W x else 0 : ℝ)) =
        -completeGraphCutIncidenceVector W (CompleteGraphCut.succPairEdge u q huq) := by
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg hpairu
  rw [rootEdgeProbe, dotProduct]
  simp only
    [Pi.add_apply, Pi.neg_apply, Pi.single_apply, sub_eq_add_neg, mul_add, mul_neg, mul_ite,
      mul_one, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hrootu, hpairp, hneg_rootp, hneg_pairu]
  rw [CompleteGraphCut.incidenceVector_apply_succPair_eq_of_root_values W huq,
    CompleteGraphCut.incidenceVector_apply_succPair_eq_of_root_values W hpq]

/-- Once one anchor root edge is inside and one is outside, the probe
value is exactly `2` times the isolated root-edge coordinate. -/
private lemma cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
    {k : ℕ} (W : Finset (Fin (2 * k + 1))) (u p q : Fin (2 * k))
    (huq : u ≠ q) (hpq : p ≠ q)
    (hp : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = 0)
    (hq : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge q) = 1) :
    completeGraphCutIncidenceVector W ⬝ᵥ rootEdgeProbe u p q huq hpq =
      2 * completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) := by
  -- The two pair edges collapse to the XOR-pattern determined by the root values at `u,p,q`.
  rw [cutIncidenceVector_dot_rootEdgeProbe, hp, hq]
  by_cases hu : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = 1
  · simp [hu]
    norm_num
  · have hu' : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = 0 := by
      rcases CompleteGraphCut.vertices_subset_zeroOne ⟨W, rfl⟩ (CompleteGraphCut.rootEdge u) with hzero | hone
      · exact hzero
      · exact False.elim (hu hone)
    simp [hu']

/-- If the anchor root edge at `q` stays on the rooted side of the cut,
then the four-edge probe evaluates to `0`. -/
private lemma cutIncidenceVector_dot_rootEdgeProbe_eq_zero_of_anchor_zero
    {k : ℕ} (W : Finset (Fin (2 * k + 1))) (u p q : Fin (2 * k))
    (huq : u ≠ q) (hpq : p ≠ q)
    (hq : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge q) = 0) :
    completeGraphCutIncidenceVector W ⬝ᵥ rootEdgeProbe u p q huq hpq = 0 := by
  have hu01 :
      completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = 0 ∨ completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = 1 := by
    simpa using CompleteGraphCut.vertices_subset_zeroOne ⟨W, rfl⟩ (CompleteGraphCut.rootEdge u)
  have hp01 :
      completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = 0 ∨ completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = 1 := by
    simpa using CompleteGraphCut.vertices_subset_zeroOne ⟨W, rfl⟩ (CompleteGraphCut.rootEdge p)
  -- Once the anchor value at `q` is `0`, the pair-edge terms cancel in every
  -- remaining `0/1` case.
  rw [cutIncidenceVector_dot_rootEdgeProbe, hq]
  rcases hu01 with hu | hu <;> rcases hp01 with hp | hp <;> simp [hu, hp]

/-- If the anchor root edge at `q` crosses the cut, the four-edge probe
records twice the difference of the two root-edge values at `u` and `p`. -/
private lemma cutIncidenceVector_dot_rootEdgeProbe_eq_two_mul_sub_of_anchor_one
    {k : ℕ} (W : Finset (Fin (2 * k + 1))) (u p q : Fin (2 * k))
    (huq : u ≠ q) (hpq : p ≠ q)
    (hq : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge q) = 1) :
    completeGraphCutIncidenceVector W ⬝ᵥ rootEdgeProbe u p q huq hpq =
      2 * (completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) - completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p)) := by
  have hu01 :
      completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = 0 ∨ completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge u) = 1 := by
    simpa using CompleteGraphCut.vertices_subset_zeroOne ⟨W, rfl⟩ (CompleteGraphCut.rootEdge u)
  have hp01 :
      completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = 0 ∨ completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = 1 := by
    simpa using CompleteGraphCut.vertices_subset_zeroOne ⟨W, rfl⟩ (CompleteGraphCut.rootEdge p)
  -- Once the anchor value at `q` is `1`, the pair-edge terms become the expected `0/1`
  -- difference across the two root edges.
  rw [cutIncidenceVector_dot_rootEdgeProbe, hq]
  rcases hu01 with hu | hu <;> rcases hp01 with hp | hp <;> simp [hu, hp] <;> norm_num

/-- A `k`-subset of `Fin (2 * k)` with `k ≥ 2` contains two distinct
inside anchors and has two distinct outside anchors. -/
private lemma powersetCard_exists_two_inside_two_outside
    (k : ℕ) (hk : 2 ≤ k)
    {U : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k) :
    ∃ p s q r : Fin (2 * k),
      p ∈ U ∧ s ∈ U ∧ s ≠ p ∧ q ∉ U ∧ r ∉ U ∧ r ≠ q := by
  have hUcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
  have hUp : 0 < U.card := by
    rw [hUcard]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hUp
  have hUerase_pos : 0 < (U.erase p).card := by
    rw [Finset.card_erase_of_mem hp, hUcard]
    omega
  obtain ⟨s, hsErase⟩ := Finset.card_pos.mp hUerase_pos
  have hs_ne : s ≠ p := (Finset.mem_erase.mp hsErase).1
  have hs : s ∈ U := (Finset.mem_erase.mp hsErase).2
  have huniv_card : (Finset.univ : Finset (Fin (2 * k))).card = 2 * k := by
    simp
  have hcompl_card : (Finset.univ \ U).card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), huniv_card, hUcard]
    omega
  have hcompl_pos : 0 < (Finset.univ \ U).card := by
    rw [hcompl_card]
    omega
  obtain ⟨q, hqCompl⟩ := Finset.card_pos.mp hcompl_pos
  have hq : q ∉ U := (Finset.mem_sdiff.mp hqCompl).2
  have hcomplErase_pos : 0 < ((Finset.univ \ U).erase q).card := by
    rw [Finset.card_erase_of_mem hqCompl, hcompl_card]
    omega
  obtain ⟨r, hrErase⟩ := Finset.card_pos.mp hcomplErase_pos
  have hr_ne : r ≠ q := (Finset.mem_erase.mp hrErase).1
  have hrCompl : r ∈ Finset.univ \ U := (Finset.mem_erase.mp hrErase).2
  have hr : r ∉ U := (Finset.mem_sdiff.mp hrCompl).2
  exact ⟨p, s, q, r, hp, hs, hs_ne, hq, hr, hr_ne⟩

/-- Every rooted subtour cut has a probe in the ambient TSP direction
where its cut functional takes the normalized value `1`. -/
private lemma rootedSubtour_cut_normalizingProbe
    (k : ℕ) (hk : 2 ≤ k)
    {U : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k) :
    ∃ w : complete_graph_edges (2 * k + 1) → ℝ,
      w ∈ (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ∧
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
            complete_graph_edges (2 * k + 1) → ℝ) w = 1 := by
  let W := Fin.rootedSubsetEmbedding (2 * k) U
  obtain ⟨p, _, q, r, hp, -, -, hq, hr, hr_ne⟩ :=
    powersetCard_exists_two_inside_two_outside k hk hU
  have hpq : p ≠ q := by
    intro hpq
    exact hq (hpq ▸ hp)
  let w : complete_graph_edges (2 * k + 1) → ℝ := (1 / 2 : ℝ) • rootEdgeProbe r p q hr_ne hpq
  have hw_mem :
      w ∈ (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction := by
    -- Scale the canonical probe that already lies in the ambient direction.
    exact Submodule.smul_mem _ _ (rootEdgeProbe_mem_affineHullDirection r p q hr_ne hpq)
  have hp0 : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge p) = 0 := by
    simpa [W, hp] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U p
  have hq1 : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge q) = 1 := by
    simpa [W, hq] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U q
  have hr1 : completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge r) = 1 := by
    simpa [W, hr] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U r
  have hprobe_eval :
      (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector W : complete_graph_edges (2 * k + 1) → ℝ)
        (rootEdgeProbe r p q hr_ne hpq) = 2 := by
    -- The chosen anchors force the raw probe to isolate the outside root edge at `r`.
    rw [dotProductEquiv_apply_apply]
    calc
      completeGraphCutIncidenceVector W ⬝ᵥ rootEdgeProbe r p q hr_ne hpq
          = 2 * completeGraphCutIncidenceVector W (CompleteGraphCut.rootEdge r) := by
              exact cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values W r p q hr_ne hpq hp0 hq1
      _ = 2 := by rw [hr1]; norm_num
  refine ⟨w, hw_mem, ?_⟩
  -- Rescaling by `1 / 2` normalizes the evaluation from `2` to `1`.
  calc
    (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector W : complete_graph_edges (2 * k + 1) → ℝ) w
        = (1 / 2 : ℝ) *
            (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector W : complete_graph_edges (2 * k + 1) → ℝ)
              (rootEdgeProbe r p q hr_ne hpq) := by
              simp [w]
    _ = (1 / 2 : ℝ) * 2 := by rw [hprobe_eval]
    _ = 1 := by norm_num

/-- The rooted subtour-face direction sits inside the ambient TSP
direction and the kernel of the corresponding cut functional. -/
private lemma rootedSubtourFace_direction_le_ambientCutKer
    (k : ℕ) (_hk : 2 ≤ k)
    {U : Finset (Fin (2 * k))}
    (_hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k) :
    (affineSpan ℝ (subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U))).direction ≤
      (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
        LinearMap.ker
          ((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
              complete_graph_edges (2 * k + 1) → ℝ)) := by
  let n := 2 * k + 1
  let W := Fin.rootedSubsetEmbedding (2 * k) U
  let D := (affineSpan ℝ (travelingSalesmanPolytope n)).direction
  let L : (complete_graph_edges n → ℝ) →ₗ[ℝ] ℝ :=
    (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector W : complete_graph_edges n → ℝ)
  have hface_subset :
      subtourFace n W ⊆ travelingSalesmanPolytope n := by
    intro x hx
    exact (mem_subtourFace_iff W x).1 hx |>.1
  have hdir_le_ambient :
      (affineSpan ℝ (subtourFace n W)).direction ≤ D := by
    -- Every face direction is in particular an ambient TSP direction.
    change
      (affineSpan ℝ (subtourFace n W)).direction ≤
        (affineSpan ℝ (travelingSalesmanPolytope n)).direction
    exact AffineSubspace.direction_le (affineSpan_mono ℝ hface_subset)
  have hlevel :
      ∀ ⦃x : complete_graph_edges n → ℝ⦄, x ∈ subtourFace n W → L x = 2 := by
    intro x hx
    -- Membership in the face means that the cut-incidence functional is tight at value `2`.
    simpa [L, dotProductEquiv_apply_apply, subtourValue_eq_dotProduct] using
      (mem_subtourFace_iff W x).1 hx |>.2
  have hdir_le_ker :
      (affineSpan ℝ (subtourFace n W)).direction ≤ LinearMap.ker L := by
    exact LinearMap.affineSpan_direction_le_ker_of_eq_on L hlevel
  -- Combine the ambient-direction and kernel inclusions into the desired intersection inclusion.
  intro v hv
  exact ⟨hdir_le_ambient hv, hdir_le_ker hv⟩

/-- The direction of a rooted subtour face is exactly the ambient TSP
direction cut by the kernel of its cut-incidence functional. -/
private lemma rootedSubtourFace_direction_eq_ambientCutKer
    (k : ℕ) (hk : 2 ≤ k)
    {U : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k) :
    (affineSpan ℝ (subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U))).direction =
      (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
        LinearMap.ker
          ((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
              complete_graph_edges (2 * k + 1) → ℝ)) := by
  let n := 2 * k + 1
  let W := Fin.rootedSubsetEmbedding (2 * k) U
  let D := (affineSpan ℝ (travelingSalesmanPolytope n)).direction
  let L : (complete_graph_edges n → ℝ) →ₗ[ℝ] ℝ :=
    (dotProductEquiv ℝ _) (completeGraphCutIncidenceVector W : complete_graph_edges n → ℝ)
  have hUcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
  have hWcard : W.card = k + 1 := by
    simpa [W, hUcard] using Fin.rootedSubsetEmbedding_card (2 * k) U
  have hfacet :
      IsFacetOf (travelingSalesmanPolytope n) (subtourFace n W) := by
    -- The rooted subset lies in the subtour facet range `2 ≤ |W| ≤ n - 2`.
    exact subtourFace_isFacet (by omega) W (by omega) (by omega)
  rcases isFacetOf_iff.mp hfacet with ⟨_, _, hface_codim⟩
  have hdir_le :
      (affineSpan ℝ (subtourFace n W)).direction ≤ D ⊓ LinearMap.ker L := by
    -- Reuse the inclusion lemma so this theorem only closes the codimension argument.
    simpa [n, D, L] using rootedSubtourFace_direction_le_ambientCutKer k hk hU
  obtain ⟨w, hwD, hw_eval⟩ := rootedSubtour_cut_normalizingProbe k hk hU
  have hcodim_ker :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
    exact submodule_finrank_inf_ker_add_one_of_eval_one D L hwD hw_eval
  have hface_codim_aux :
      Module.finrank ℝ ↥((affineSpan ℝ (subtourFace n W)).direction) + 1 =
        Module.finrank ℝ ↥D := by
    simpa [D] using hface_codim
  have hfin :
      Module.finrank ℝ ↥((affineSpan ℝ (subtourFace n W)).direction) =
        Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) := by
    omega
  -- Equal codimension-one dimensions upgrade the kernel inclusion to equality.
  exact Submodule.eq_of_le_of_finrank_eq hdir_le hfin

/-- Equal rooted subtour faces force the two restricted cut functionals
to differ only by a nonzero scalar on the ambient TSP direction. -/
private lemma equalRootedSubtourFaces_infKer_eq
    (k : ℕ) (hk : 2 ≤ k)
    {U V : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hV : V ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hface :
      subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U) =
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V)) :
    (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
        LinearMap.ker
          ((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
              complete_graph_edges (2 * k + 1) → ℝ)) =
      (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
        LinearMap.ker
          ((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)) := by
  -- Compare the two ambient cut kernels through the common rooted subtour face direction.
  calc
    (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
        LinearMap.ker
          ((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
              complete_graph_edges (2 * k + 1) → ℝ))
        =
          (affineSpan ℝ
            (subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U))).direction := by
            simpa using (rootedSubtourFace_direction_eq_ambientCutKer k hk hU).symm
    _ =
        (affineSpan ℝ
          (subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V))).direction := by
          simpa using congrArg (fun s ↦ (affineSpan ℝ s).direction) hface
    _ =
        (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
          LinearMap.ker
            ((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                complete_graph_edges (2 * k + 1) → ℝ)) := by
                  simpa using rootedSubtourFace_direction_eq_ambientCutKer k hk hV

/-- Equal rooted subtour faces force the restricted cut maps to have the
same kernel on the ambient TSP direction. -/
private lemma equalRootedSubtourFaces_restrictedCut_kernel_eq
    (k : ℕ) (hk : 2 ≤ k)
    {U V : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hV : V ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hface :
      subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U) =
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V)) :
    LinearMap.ker
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
      LinearMap.ker
        (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) := by
  exact LinearMap.ker_domRestrict_eq_of_inf_ker_eq
    ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)
    ((dotProductEquiv ℝ _)
      (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
        complete_graph_edges (2 * k + 1) → ℝ))
    ((dotProductEquiv ℝ _)
      (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
        complete_graph_edges (2 * k + 1) → ℝ))
    (equalRootedSubtourFaces_infKer_eq k hk hU hV hface)

/-- Equal rooted subtour faces force the two restricted cut functionals
to differ only by a nonzero scalar on the ambient TSP direction. -/
private lemma equalRootedSubtourFaces_restrictedCut_smul
    (k : ℕ) (hk : 2 ≤ k)
    {U V : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hV : V ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hface :
      subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U) =
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V)) :
    ∃ t : ℝ, t ≠ 0 ∧
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) := by
  have hinf :
      (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
          LinearMap.ker
            ((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)) =
        (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction ⊓
          LinearMap.ker
            ((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                complete_graph_edges (2 * k + 1) → ℝ)) :=
    equalRootedSubtourFaces_infKer_eq k hk hU hV hface
  have hker :
      LinearMap.ker
        (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        LinearMap.ker
          (((dotProductEquiv ℝ _)
                (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                  complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
              ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) :=
    equalRootedSubtourFaces_restrictedCut_kernel_eq k hk hU hV hface
  obtain ⟨wU, hwUD, hwU_eval⟩ := rootedSubtour_cut_normalizingProbe k hk hU
  obtain ⟨wV, hwVD, hwV_eval⟩ := rootedSubtour_cut_normalizingProbe k hk hV
  have hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        ((((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) ⟨wU, hwUD⟩) •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) := by
    -- Once the restricted kernels agree, the `U`-normalizing probe fixes the scalar.
    refine LinearMap.eq_smul_of_ker_eq_of_apply_eq_one hker ?_
    simpa [LinearMap.domRestrict_apply] using hwU_eval
  have ht_ne :
      ((((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) ⟨wU, hwUD⟩) ≠ 0 := by
    intro ht_zero
    have hzeroMap :
        (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) = 0 := by
      rw [hsmul, ht_zero, zero_smul]
    have hvalue0 :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ) wV = 0 := by
      simpa [LinearMap.domRestrict_apply] using
        congrArg
          (fun f :
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction →ₗ[ℝ] ℝ) ↦
              f ⟨wV, hwVD⟩)
          hzeroMap
    have hvalue : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) =
            (dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
                complete_graph_edges (2 * k + 1) → ℝ) wV := by
                  simpa using hwV_eval.symm
        _ = 0 := hvalue0
    exact one_ne_zero hvalue
  refine
    ⟨((((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) ⟨wU, hwUD⟩),
      ht_ne, ?_⟩
  simpa using hsmul

/-- Once the two rooted cut functionals agree up to a nonzero scalar on
the ambient TSP direction, the target rooted cut matches the source anchor values and the scalar
is forced to be `1`. -/
private lemma rootedSubtour_restrictedCut_smul_apply
    (k : ℕ)
    {U V : Finset (Fin (2 * k))}
    {t : ℝ}
    (hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)))
    {w : complete_graph_edges (2 * k + 1) → ℝ}
    (hw : w ∈ (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction) :
    (dotProductEquiv ℝ _)
        (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
          complete_graph_edges (2 * k + 1) → ℝ) w =
      t *
        (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
            complete_graph_edges (2 * k + 1) → ℝ) w := by
  -- Evaluate the restricted scalar identity on the ambient direction vector `w`.
  simpa [LinearMap.domRestrict_apply, smul_eq_mul] using
    congrArg
      (fun f :
        ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction →ₗ[ℝ] ℝ) ↦
          f ⟨w, hw⟩)
      hsmul

/-- The target rooted cut must cross the root edge at each source
outside anchor. -/
private lemma rootedSubtour_target_qValue_eq_one_of_restrictedCut_smul
    (k : ℕ)
    {U V : Finset (Fin (2 * k))}
    {t : ℝ}
    (ht_ne : t ≠ 0)
    (hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)))
    {p q r : Fin (2 * k)}
    (hp : p ∈ U)
    (hq : q ∉ U)
    (hr : r ∉ U)
    (hr_ne : r ≠ q) :
    completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge q) = 1 := by
  let WU := Fin.rootedSubsetEmbedding (2 * k) U
  let WV := Fin.rootedSubsetEmbedding (2 * k) V
  have hpq : p ≠ q := by
    intro hpq
    exact hq (hpq ▸ hp)
  have hp0U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge p) = 0 := by
    simpa [WU, hp] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U p
  have hq1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) = 1 := by
    simpa [WU, hq] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U q
  have hr1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) = 1 := by
    simpa [WU, hr] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U r
  have hprobe_mem :
      rootEdgeProbe r p q hr_ne hpq ∈
        (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction :=
    rootEdgeProbe_mem_affineHullDirection r p q hr_ne hpq
  have hprobe_rel :
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
          (rootEdgeProbe r p q hr_ne hpq) =
        t *
          (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) :=
    rootedSubtour_restrictedCut_smul_apply k hsmul hprobe_mem
  rcases CompleteGraphCut.vertices_subset_zeroOne ⟨WV, rfl⟩ (CompleteGraphCut.rootEdge q) with hq0V | hq1V
  · have hUeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) = 2 := by
      rw [dotProductEquiv_apply_apply]
      calc
        completeGraphCutIncidenceVector WU ⬝ᵥ rootEdgeProbe r p q hr_ne hpq
            = 2 * completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) := by
                exact
                  cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
                    WU r p q hr_ne hpq hp0U hq1U
        _ = 2 := by rw [hr1U]; norm_num
    have hVeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) = 0 := by
      rw [dotProductEquiv_apply_apply]
      exact cutIncidenceVector_dot_rootEdgeProbe_eq_zero_of_anchor_zero
        WV r p q hr_ne hpq hq0V
    rw [hUeval, hVeval] at hprobe_rel
    have : t = 0 := by linarith
    exact False.elim (ht_ne this)
  · exact hq1V

/-- The target rooted cut must also cross any second source outside
anchor. -/
private lemma rootedSubtour_target_rValue_eq_one_of_restrictedCut_smul
    (k : ℕ)
    {U V : Finset (Fin (2 * k))}
    {t : ℝ}
    (ht_ne : t ≠ 0)
    (hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)))
    {p q r : Fin (2 * k)}
    (hp : p ∈ U)
    (hq : q ∉ U)
    (hr : r ∉ U)
    (hr_ne : r ≠ q) :
    completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge r) = 1 := by
  let WU := Fin.rootedSubsetEmbedding (2 * k) U
  let WV := Fin.rootedSubsetEmbedding (2 * k) V
  have hpr : p ≠ r := by
    intro hpr
    exact hr (hpr ▸ hp)
  have hp0U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge p) = 0 := by
    simpa [WU, hp] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U p
  have hq1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) = 1 := by
    simpa [WU, hq] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U q
  have hr1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) = 1 := by
    simpa [WU, hr] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U r
  have hprobe_mem :
      rootEdgeProbe q p r hr_ne.symm hpr ∈
        (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction :=
    rootEdgeProbe_mem_affineHullDirection q p r hr_ne.symm hpr
  have hprobe_rel :
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
          (rootEdgeProbe q p r hr_ne.symm hpr) =
        t *
          (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe q p r hr_ne.symm hpr) :=
    rootedSubtour_restrictedCut_smul_apply k hsmul hprobe_mem
  rcases CompleteGraphCut.vertices_subset_zeroOne ⟨WV, rfl⟩ (CompleteGraphCut.rootEdge r) with hr0V | hr1V
  · have hUeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe q p r hr_ne.symm hpr) = 2 := by
      rw [dotProductEquiv_apply_apply]
      calc
        completeGraphCutIncidenceVector WU ⬝ᵥ rootEdgeProbe q p r hr_ne.symm hpr
            = 2 * completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) := by
                exact
                  cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
                    WU q p r hr_ne.symm hpr hp0U hr1U
        _ = 2 := by rw [hq1U]; norm_num
    have hVeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe q p r hr_ne.symm hpr) = 0 := by
      rw [dotProductEquiv_apply_apply]
      exact cutIncidenceVector_dot_rootEdgeProbe_eq_zero_of_anchor_zero
        WV q p r hr_ne.symm hpr hr0V
    rw [hUeval, hVeval] at hprobe_rel
    have : t = 0 := by linarith
    exact False.elim (ht_ne this)
  · exact hr1V

/-- The target rooted cut keeps the source inside anchor on the rooted
side once both outside anchors have been identified. -/
private lemma rootedSubtour_target_pValue_eq_zero_of_restrictedCut_smul
    (k : ℕ)
    {U V : Finset (Fin (2 * k))}
    {t : ℝ}
    (ht_ne : t ≠ 0)
    (hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)))
    {p q r : Fin (2 * k)}
    (hp : p ∈ U)
    (hq : q ∉ U)
    (hr : r ∉ U)
    (hr_ne : r ≠ q)
    (hq1V : completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge q) = 1)
    (hr1V : completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge r) = 1) :
    completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge p) = 0 := by
  let WU := Fin.rootedSubsetEmbedding (2 * k) U
  let WV := Fin.rootedSubsetEmbedding (2 * k) V
  have hpq : p ≠ q := by
    intro hpq
    exact hq (hpq ▸ hp)
  have hp0U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge p) = 0 := by
    simpa [WU, hp] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U p
  have hq1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) = 1 := by
    simpa [WU, hq] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U q
  have hr1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) = 1 := by
    simpa [WU, hr] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U r
  have hprobe_mem :
      rootEdgeProbe r p q hr_ne hpq ∈
        (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction :=
    rootEdgeProbe_mem_affineHullDirection r p q hr_ne hpq
  have hprobe_rel :
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
          (rootEdgeProbe r p q hr_ne hpq) =
        t *
          (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) :=
    rootedSubtour_restrictedCut_smul_apply k hsmul hprobe_mem
  rcases CompleteGraphCut.vertices_subset_zeroOne ⟨WV, rfl⟩ (CompleteGraphCut.rootEdge p) with hp0V | hp1V
  · exact hp0V
  · have hUeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) = 2 := by
      rw [dotProductEquiv_apply_apply]
      calc
        completeGraphCutIncidenceVector WU ⬝ᵥ rootEdgeProbe r p q hr_ne hpq
            = 2 * completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) := by
                exact
                  cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
                    WU r p q hr_ne hpq hp0U hq1U
        _ = 2 := by rw [hr1U]; norm_num
    have hVeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) = 0 := by
      rw [dotProductEquiv_apply_apply]
      calc
        completeGraphCutIncidenceVector WV ⬝ᵥ rootEdgeProbe r p q hr_ne hpq
            = 2 *
                (completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge r) -
                  completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge p)) := by
                    exact
                      cutIncidenceVector_dot_rootEdgeProbe_eq_two_mul_sub_of_anchor_one
                        WV r p q hr_ne hpq hq1V
        _ = 0 := by linarith [hr1V, hp1V]
    rw [hUeval, hVeval] at hprobe_rel
    have : t = 0 := by linarith
    exact False.elim (ht_ne this)

/-- Once the target rooted cut matches the source anchor values, the
restricted-cut scalar is forced to be `1`. -/
private lemma rootedSubtour_scalar_eq_one_of_restrictedCut_smul
    (k : ℕ)
    {U V : Finset (Fin (2 * k))}
    {t : ℝ}
    (hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)))
    {p q r : Fin (2 * k)}
    (hp : p ∈ U)
    (hq : q ∉ U)
    (hr : r ∉ U)
    (hr_ne : r ≠ q)
    (hq1V : completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge q) = 1)
    (hr1V : completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge r) = 1)
    (hp0V : completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge p) = 0) :
    t = 1 := by
  let WU := Fin.rootedSubsetEmbedding (2 * k) U
  let WV := Fin.rootedSubsetEmbedding (2 * k) V
  have hpq : p ≠ q := by
    intro hpq
    exact hq (hpq ▸ hp)
  have hp0U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge p) = 0 := by
    simpa [WU, hp] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U p
  have hq1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) = 1 := by
    simpa [WU, hq] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U q
  have hr1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) = 1 := by
    simpa [WU, hr] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U r
  have hprobe_mem :
      rootEdgeProbe r p q hr_ne hpq ∈
        (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction :=
    rootEdgeProbe_mem_affineHullDirection r p q hr_ne hpq
  have hprobe_rel :
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
          (rootEdgeProbe r p q hr_ne hpq) =
        t *
          (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe r p q hr_ne hpq) :=
    rootedSubtour_restrictedCut_smul_apply k hsmul hprobe_mem
  have hUeval :
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
          (rootEdgeProbe r p q hr_ne hpq) = 2 := by
    rw [dotProductEquiv_apply_apply]
    calc
      completeGraphCutIncidenceVector WU ⬝ᵥ rootEdgeProbe r p q hr_ne hpq
          = 2 * completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge r) := by
              exact
                cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
                  WU r p q hr_ne hpq hp0U hq1U
      _ = 2 := by rw [hr1U]; norm_num
  have hVeval :
      (dotProductEquiv ℝ _)
          (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
          (rootEdgeProbe r p q hr_ne hpq) = 2 := by
    rw [dotProductEquiv_apply_apply]
    calc
      completeGraphCutIncidenceVector WV ⬝ᵥ rootEdgeProbe r p q hr_ne hpq
          = 2 * completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge r) := by
              exact
                cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
                  WV r p q hr_ne hpq hp0V hq1V
      _ = 2 := by rw [hr1V]; norm_num
  rw [hUeval, hVeval] at hprobe_rel
  linarith

/-- Once the two rooted cut functionals agree up to a nonzero scalar on
the ambient TSP direction, the target rooted cut matches the source anchor values and the scalar
is forced to be `1`. -/
private lemma rootedSubtour_targetAnchorValues_of_restrictedCut_smul
    (k : ℕ)
    {U V : Finset (Fin (2 * k))}
    {t : ℝ}
    (ht_ne : t ≠ 0)
    (hsmul :
      (((dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) :
              complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
          ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)) =
        t •
          (((dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) :
                complete_graph_edges (2 * k + 1) → ℝ)).domRestrict
            ((affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction)))
    {p q r : Fin (2 * k)}
    (hp : p ∈ U)
    (hq : q ∉ U)
    (hr : r ∉ U)
    (hr_ne : r ≠ q) :
    let WV := Fin.rootedSubsetEmbedding (2 * k) V
    completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge q) = 1 ∧
      completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge r) = 1 ∧
        completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge p) = 0 ∧
          t = 1 := by
  let WV := Fin.rootedSubsetEmbedding (2 * k) V
  have hq1V :
      completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge q) = 1 := by
    simpa [WV] using
      rootedSubtour_target_qValue_eq_one_of_restrictedCut_smul k ht_ne hsmul hp hq hr hr_ne
  have hr1V :
      completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge r) = 1 := by
    simpa [WV] using
      rootedSubtour_target_rValue_eq_one_of_restrictedCut_smul k ht_ne hsmul hp hq hr hr_ne
  have hp0V :
      completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge p) = 0 := by
    simpa [WV] using
      rootedSubtour_target_pValue_eq_zero_of_restrictedCut_smul
        k ht_ne hsmul hp hq hr hr_ne
          (by simpa [WV] using hq1V)
          (by simpa [WV] using hr1V)
  have ht_one : t = 1 :=
    rootedSubtour_scalar_eq_one_of_restrictedCut_smul
      k hsmul hp hq hr hr_ne
        (by simpa [WV] using hq1V)
        (by simpa [WV] using hr1V)
        (by simpa [WV] using hp0V)
  exact ⟨hq1V, hr1V, hp0V, ht_one⟩

/-- Every rooted embedded `k`-subset yields a transported subtour facet of
`reindexed (2 * k + 1)`. -/
private lemma rootedSubtourFacet_mapsToFacet
    (k : ℕ) (hk : 2 ≤ k) :
    Set.MapsTo
      (fun U : Finset (Fin (2 * k)) ↦
        ((LinearEquiv.funCongrLeft ℝ ℝ
            (Fintype.equivFin (complete_graph_edges (2 * k + 1)))).symm ''
          subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U)))
      ((Finset.univ : Finset (Fin (2 * k))).powersetCard k)
      {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
          IsFacetOf (reindexed (2 * k + 1)) F} := by
  intro U hU
  have hUcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
  have hrooted_card : (Fin.rootedSubsetEmbedding (2 * k) U).card = k + 1 := by
    -- Rewrite the rooted cardinality through the source family cardinality `|U| = k`.
    simpa [hUcard] using Fin.rootedSubsetEmbedding_card (2 * k) U
  -- The rooted shore satisfies the subtour facet bounds.
  refine reindexed_subtourFace_isFacet (by omega) (Fin.rootedSubsetEmbedding (2 * k) U) ?_ ?_
  · omega
  · omega

/-- The remaining combinatorial separator step is exactly the injectivity
of the rooted subtour-face map on the source `k`-subset family. -/
private lemma rootedSubtour_rootEdgeValues_eq_of_face_eq
    (k : ℕ) (hk : 2 ≤ k)
    {U V : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hV : V ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hface :
      subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U) =
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V)) :
    ∀ u : Fin (2 * k),
      completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) (CompleteGraphCut.rootEdge u) =
        completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) (CompleteGraphCut.rootEdge u) := by
  let WU := Fin.rootedSubsetEmbedding (2 * k) U
  let WV := Fin.rootedSubsetEmbedding (2 * k) V
  obtain ⟨t, ht_ne, hsmul⟩ := equalRootedSubtourFaces_restrictedCut_smul k hk hU hV hface
  obtain ⟨p, _, q, r, hp, -, -, hq, hr, hr_ne⟩ :=
    powersetCard_exists_two_inside_two_outside k hk hU
  have hpq : p ≠ q := by
    intro hpq
    exact hq (hpq ▸ hp)
  have hp0U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge p) = 0 := by
    -- The inside anchor `p` stays on the rooted side of the source cut.
    simpa [WU, hp] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U p
  have hq1U :
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) = 1 := by
    -- The outside anchor `q` crosses the source cut at the root edge.
    simpa [WU, hq] using cutIncidenceVector_rootedOddSubsetEmbedding_rootEdge k U q
  obtain ⟨hq1V, hr1V, hp0V, ht_one⟩ := by
    -- Recover the target anchor values and normalize the scalar in one reusable step.
    simpa [WU, WV] using
      rootedSubtour_targetAnchorValues_of_restrictedCut_smul k ht_ne hsmul hp hq hr hr_ne
  intro u
  by_cases huq : u = q
  · subst u
    calc
      completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge q) = 1 := hq1U
      _ = completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge q) := hq1V.symm
  · have hprobe_mem :
        rootEdgeProbe u p q huq hpq ∈
          (affineSpan ℝ (travelingSalesmanPolytope (2 * k + 1))).direction :=
      rootEdgeProbe_mem_affineHullDirection u p q huq hpq
    have hprobe_rel :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe u p q huq hpq) =
          t *
            (dotProductEquiv ℝ _)
              (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
              (rootEdgeProbe u p q huq hpq) :=
      rootedSubtour_restrictedCut_smul_apply k hsmul hprobe_mem
    have hUeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WU : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe u p q huq hpq) =
          2 * completeGraphCutIncidenceVector WU (CompleteGraphCut.rootEdge u) := by
      rw [dotProductEquiv_apply_apply]
      exact
        cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
          WU u p q huq hpq hp0U hq1U
    have hVeval :
        (dotProductEquiv ℝ _)
            (completeGraphCutIncidenceVector WV : complete_graph_edges (2 * k + 1) → ℝ)
            (rootEdgeProbe u p q huq hpq) =
          2 * completeGraphCutIncidenceVector WV (CompleteGraphCut.rootEdge u) := by
      rw [dotProductEquiv_apply_apply]
      exact
        cutIncidenceVector_dot_rootEdgeProbe_of_anchor_values
          WV u p q huq hpq hp0V hq1V
    rw [hUeval, hVeval, ht_one] at hprobe_rel
    linarith

/-- Equal subtour faces from balanced rooted shores have the same cut incidence vector. -/
private lemma rootedSubtourFace_eq_implies_cutIncidence_eq
    (k : ℕ) (hk : 2 ≤ k)
    {U V : Finset (Fin (2 * k))}
    (hU : U ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hV : V ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k)
    (hface :
      subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U) =
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V)) :
    completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) U) =
      completeGraphCutIncidenceVector (Fin.rootedSubsetEmbedding (2 * k) V) := by
  -- First recover all root-edge coordinates from the probe comparison, and
  -- only then reconstruct the full cut vector from those canonical coordinates.
  exact CompleteGraphCut.incidenceVector_eq_of_root_values_eq _ _
    (rootedSubtour_rootEdgeValues_eq_of_face_eq k hk hU hV hface)

/-- The remaining combinatorial separator step is exactly the injectivity
of the rooted subtour-face map on the source `k`-subset family. -/
private lemma rootedSubtourFacet_injOnPowersetCard
    (k : ℕ) (hk : 2 ≤ k) :
    Set.InjOn
      (fun U : Finset (Fin (2 * k)) ↦
        ((LinearEquiv.funCongrLeft ℝ ℝ
            (Fintype.equivFin (complete_graph_edges (2 * k + 1)))).symm ''
          subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U)))
      ((Finset.univ : Finset (Fin (2 * k))).powersetCard k) := by
  intro U hU V hV hface
  let e := LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (complete_graph_edges (2 * k + 1)))
  have hnative :
      subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U) =
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V) := by
    -- Pull the transported face equality back through the coordinate equivalence in one step.
    exact
      (Equiv.image_eq_iff_eq e.symm.toEquiv
        (subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U))
        (subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) V))).mp hface
  -- The cut vector already determines the rooted source subset.
  exact rootedOddSubsetEmbedding_eq_of_cutIncidenceVector_eq k
    (rootedSubtourFace_eq_implies_cutIncidence_eq k hk hU hV hnative)

/-- The rooted odd-cardinality subtour family contributes at least
`Nat.centralBinom k` distinct facets to the reindexed traveling salesman polytope. -/
lemma centralBinom_le_facetCount
    (k : ℕ) (hk : 2 ≤ k) :
    Nat.centralBinom k ≤
      {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
          IsFacetOf (reindexed (2 * k + 1)) F}.ncard := by
  let source :
      Set (Finset (Fin (2 * k))) :=
    (Finset.univ : Finset (Fin (2 * k))).powersetCard k
  let facetMap :
      Finset (Fin (2 * k)) →
        Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) :=
    fun U ↦
      ((LinearEquiv.funCongrLeft ℝ ℝ
          (Fintype.equivFin (complete_graph_edges (2 * k + 1)))).symm ''
        subtourFace (2 * k + 1) (Fin.rootedSubsetEmbedding (2 * k) U))
  have hsource :
      source.ncard = Nat.centralBinom k := by
    -- The source family is exactly the `k`-subsets of `Fin (2 * k)`.
    simp [source, Nat.centralBinom]
  have hfacet_le :
      source.ncard ≤
        {F : Set (Fin (Fintype.card (complete_graph_edges (2 * k + 1))) → ℝ) |
            IsFacetOf (reindexed (2 * k + 1)) F}.ncard := by
    -- Compare the counted source family with the facet owner through the rooted subtour-face map.
    exact Set.ncard_le_ncard_of_injOn facetMap
      (rootedSubtourFacet_mapsToFacet k hk)
      (rootedSubtourFacet_injOnPowersetCard k hk)
      (polytope_finite_facets (reindexed_isPolytope (2 * k + 1)))
  -- Substitute the source cardinality to recover the advertised central-binomial lower bound.
  simpa [hsource] using hfacet_le

end TravelingSalesmanPolytope
