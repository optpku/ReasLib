/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Subtour
public import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.MkIffOfInductiveProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comb inequalities for the traveling salesman polytope

A comb consists of a handle and an odd number of at least three disjoint
teeth, each meeting the handle and also containing a vertex outside it.
Under the degree-two equations, the induced-edge form of the comb inequality
is equivalent to a lower bound of `3 * k + 1` on the total boundary weight
of the handle and the `k` teeth. The inequality holds on each Hamiltonian
tour and hence on the convex hull of tour incidence vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 7.
-/

open Classical CompleteGraphCut SimpleGraph
open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace TravelingSalesmanPolytope

variable {n k : ℕ}

/-- `IsComb handle teeth` records the standard comb hypotheses for the handle `handle` and the
teeth `teeth 0, ..., teeth (k - 1)`. -/
@[mk_iff isComb_iff]
structure IsComb (handle : Finset (Fin n)) (teeth : Fin k → Finset (Fin n)) : Prop where
  /-- A comb has an odd number of teeth. -/
  odd_card : Odd k
  /-- A comb has at least three teeth. -/
  three_le_card : 3 ≤ k
  /-- Distinct teeth are disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (teeth i) (teeth j)
  /-- Each tooth meets the handle. -/
  inter_nonempty : ∀ i : Fin k, (teeth i ∩ handle).Nonempty
  /-- Each tooth also has a vertex outside the handle. -/
  diff_nonempty : ∀ i : Fin k, (teeth i \ handle).Nonempty

/-- A handle and indexed teeth form a comb exactly when the teeth are odd in number,
number at least three, are pairwise disjoint, and each meets both sides of the handle. -/
add_decl_doc isComb_iff

/-- Permuting the tooth indices of a comb preserves the comb conditions for the same handle. -/
def IsComb.reindex {handle : Finset (Fin n)} {teeth : Fin k → Finset (Fin n)}
    (h : IsComb handle teeth) (σ : Equiv.Perm (Fin k)) : IsComb handle (teeth ∘ σ) where
  odd_card := h.odd_card
  three_le_card := h.three_le_card
  pairwise_disjoint := fun {i j} hij ↦
    h.pairwise_disjoint (i := σ i) (j := σ j) (fun heq ↦ hij (σ.injective heq))
  inter_nonempty := fun i ↦ h.inter_nonempty (σ i)
  diff_nonempty := fun i ↦ h.diff_nonempty (σ i)

/-- The coefficient of the comb inequality on the edge `e`: one copy for the handle and one copy
for each tooth whose induced subgraph in the complete graph contains `e`. -/
def combCoefficient (handle : Finset (Fin n)) (teeth : Fin k → Finset (Fin n)) :
    complete_graph_edges n → ℝ :=
  fun e ↦
    (if e.1 ∈ ((⊤ : (completeGraph (Fin n)).Subgraph).induce (handle : Set (Fin n))).edgeSet
      then (1 : ℝ) else 0) +
      ∑ i : Fin k,
        if e.1 ∈ ((⊤ : (completeGraph (Fin n)).Subgraph).induce (teeth i : Set (Fin n))).edgeSet
        then (1 : ℝ) else 0

/-- Evaluating the comb coefficient at `e` gives one copy from the handle and one copy from each
tooth that induces `e`. -/
theorem combCoefficient_apply
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (e : complete_graph_edges n) :
    combCoefficient handle teeth e =
      (if e.1 ∈ ((⊤ : (completeGraph (Fin n)).Subgraph).induce (handle : Set (Fin n))).edgeSet
        then (1 : ℝ) else 0) +
        ∑ i : Fin k,
          if e.1 ∈ ((⊤ : (completeGraph (Fin n)).Subgraph).induce (teeth i : Set (Fin n))).edgeSet
          then (1 : ℝ) else 0 := by
  rfl

/-- The comb bound is the sum of the handle and tooth cardinalities minus the
natural quotient `(3 * k + 1) / 2`, with all terms cast to real numbers. -/
def combRhs (handle : Finset (Fin n)) (teeth : Fin k → Finset (Fin n)) : ℝ :=
  (handle.card : ℝ) + ∑ i : Fin k, ((teeth i).card : ℝ) -
    ((((3 : ℕ) * k + 1) / 2 : ℕ) : ℝ)

/-- Evaluating the comb coefficient against an edge vector gives the total weight
of the induced edges of the handle plus the corresponding weights of all teeth. -/
theorem combCoefficient_dot
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (x : complete_graph_edges n → ℝ) :
    combCoefficient handle teeth ⬝ᵥ x =
      (inducedEdges handle).sum x + ∑ i : Fin k, (inducedEdges (teeth i)).sum x := by
  have hindicator (S : Finset (Fin n)) (e : complete_graph_edges n) :
      (if e.1 ∈ ((⊤ : (completeGraph (Fin n)).Subgraph).induce (S : Set (Fin n))).edgeSet
        then (1 : ℝ) else 0) = if e ∈ inducedEdges S then 1 else 0 := by
    have hmem : e ∈ inducedEdges S ↔
        e.1 ∈ ((⊤ : (completeGraph (Fin n)).Subgraph).induce (S : Set (Fin n))).edgeSet := by
      rw [inducedEdges, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, completeGraphEdge_coe]
    by_cases he : e ∈ inducedEdges S
    · simp [he, hmem.mp he]
    · have hnot := mt hmem.mpr he
      simp [he, hnot]
  calc
    combCoefficient handle teeth ⬝ᵥ x =
        (∑ e : complete_graph_edges n, if e ∈ inducedEdges handle then x e else 0) +
          ∑ i : Fin k, ∑ e : complete_graph_edges n,
            if e ∈ inducedEdges (teeth i) then x e else 0 := by
          simp_rw [dotProduct, combCoefficient_apply, hindicator, add_mul, Finset.sum_add_distrib,
            Finset.sum_mul, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_comm]
    _ = (inducedEdges handle).sum x + ∑ i : Fin k, (inducedEdges (teeth i)).sum x := by
          simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The vertex sets of a comb, with the handle at index zero and `teeth i` at index `i.succ`. -/
def combSets (handle : Finset (Fin n)) (teeth : Fin k → Finset (Fin n)) :
    Fin (k + 1) → Finset (Fin n) :=
  Fin.cases handle teeth

/-- For any edge weights, the sum of the boundary weights of the indexed comb sets is the
boundary weight of the handle plus the sum of the boundary weights of the teeth. -/
theorem sum_subtourValue_combSets
    (handle : Finset (Fin n)) (teeth : Fin k → Finset (Fin n))
    (x : complete_graph_edges n → ℝ) :
    (∑ i : Fin (k + 1), subtourValue (combSets handle teeth i) x) =
      subtourValue handle x + ∑ i : Fin k, subtourValue (teeth i) x := by
  simp [Fin.sum_univ_succ, combSets]

/-- For real edge weights with incident weight two at each vertex and an odd number `k` of
teeth, the comb inequality is equivalent to the sum of the handle and tooth boundary weights
being at least `3 * k + 1`. -/
theorem combInequality_iff_cutSum
    (handle : Finset (Fin n)) (teeth : Fin k → Finset (Fin n)) (hk : Odd k)
    {x : complete_graph_edges n → ℝ} (hx_degree : x ∈ travelingSalesmanDegreeConstraintSet n) :
    combCoefficient handle teeth ⬝ᵥ x ≤ combRhs handle teeth ↔
      ∑ i : Fin (k + 1), subtourValue (combSets handle teeth i) x ≥ (3 * k + 1 : ℝ) := by
  have hsum_teeth :
      (∑ i : Fin k, (inducedEdges (teeth i)).sum x) =
        (∑ i : Fin k, ((teeth i).card : ℝ)) - ∑ i : Fin k, subtourValue (teeth i) x / 2 := by
    simp_rw [inducedEdgeSum_eq_card_sub_half_subtour _ hx_degree, Finset.sum_sub_distrib]
  have htooth_half :
      (∑ i : Fin k, subtourValue (teeth i) x / 2) =
        (∑ i : Fin k, subtourValue (teeth i) x) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hk_even : Even (3 * k + 1) := by
    rcases hk with ⟨m, hm⟩
    refine ⟨3 * m + 2, ?_⟩
    omega
  have hhalf_rhs : (((3 * k + 1) / 2 : ℕ) : ℝ) = (3 * k + 1 : ℝ) / 2 := by
    rcases hk_even with ⟨m, hm⟩
    have hdiv : (3 * k + 1) / 2 = m := by omega
    have hm_real : (3 * k + 1 : ℝ) = m + m := by exact_mod_cast hm
    rw [hdiv, hm_real]
    ring
  rw [combCoefficient_dot, inducedEdgeSum_eq_card_sub_half_subtour handle hx_degree,
    hsum_teeth, htooth_half, combRhs, hhalf_rhs, sum_subtourValue_combSets]
  constructor <;> intro h <;> linarith

/-- The cross edges of tooth `i` connect `teeth i \ handle` to
`teeth i ∩ handle`. -/
private def toothCrossEdgeFinset
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (i : Fin k) :
    Finset (complete_graph_edges n) :=
  Finset.univ.filter fun e ↦
    (e.1.out.1 ∈ teeth i \ handle ∧ e.1.out.2 ∈ teeth i ∩ handle) ∨
      (e.1.out.2 ∈ teeth i \ handle ∧ e.1.out.1 ∈ teeth i ∩ handle)

/-- Membership in the tooth cross-edge finset is exactly the endpoint
predicate used to define it. -/
private theorem mem_toothCrossEdgeFinset_iff
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (i : Fin k)
    (e : complete_graph_edges n) :
    e ∈ toothCrossEdgeFinset handle teeth i ↔
      (e.1.out.1 ∈ teeth i \ handle ∧ e.1.out.2 ∈ teeth i ∩ handle) ∨
        (e.1.out.2 ∈ teeth i \ handle ∧ e.1.out.1 ∈ teeth i ∩ handle) := by
  -- This is just the defining filter condition.
  simp [toothCrossEdgeFinset]

/-- Membership in the cross-edge finset spells out the endpoint
conditions on the tooth and the handle. -/
private theorem mem_toothCrossEdgeFinset_iff_endpoints
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (i : Fin k)
    (e : complete_graph_edges n) :
    e ∈ toothCrossEdgeFinset handle teeth i ↔
      (e.1.out.1 ∈ teeth i ∧ e.1.out.1 ∉ handle ∧
          e.1.out.2 ∈ teeth i ∧ e.1.out.2 ∈ handle) ∨
        (e.1.out.2 ∈ teeth i ∧ e.1.out.2 ∉ handle ∧
          e.1.out.1 ∈ teeth i ∧ e.1.out.1 ∈ handle) := by
  rw [mem_toothCrossEdgeFinset_iff]
  simp only [Finset.mem_sdiff, Finset.mem_inter, and_assoc]

/-- Membership in `inducedEdges (S \ T)` means both endpoints
lie in `S` and outside `T`. -/
private theorem mem_induced_edge_finset_sdiff_iff
    {n : ℕ} (S T : Finset (Fin n)) (e : complete_graph_edges n) :
    e ∈ inducedEdges (S \ T) ↔
      e.1.out.1 ∈ S ∧ e.1.out.1 ∉ T ∧ e.1.out.2 ∈ S ∧ e.1.out.2 ∉ T := by
  rw [mem_inducedEdges_iff]
  simp only [Finset.mem_sdiff, and_assoc]

/-- Membership in `inducedEdges (S ∩ T)` means both endpoints
lie in both `S` and `T`. -/
private theorem mem_induced_edge_finset_inter_iff
    {n : ℕ} (S T : Finset (Fin n)) (e : complete_graph_edges n) :
    e ∈ inducedEdges (S ∩ T) ↔
      e.1.out.1 ∈ S ∧ e.1.out.1 ∈ T ∧ e.1.out.2 ∈ S ∧ e.1.out.2 ∈ T := by
  rw [mem_inducedEdges_iff]
  simp only [Finset.mem_inter, and_assoc]

/-- Every tooth cross edge is also induced by the tooth itself. -/
private theorem mem_induced_edge_finset_of_mem_toothCrossEdge
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (i : Fin k)
    (e : complete_graph_edges n)
    (he : e ∈ toothCrossEdgeFinset handle teeth i) :
    e ∈ inducedEdges (teeth i) := by
  -- Both endpoints of a tooth cross edge lie in the same tooth by construction.
  rw [mem_inducedEdges_iff]
  rcases (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).1 he with h | h
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨h.2.2.1, h.1⟩

/-- Every tooth cross edge lies in the handle cut `δ(handle)`. -/
private theorem mem_edge_boundary_finset_of_mem_toothCrossEdge
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (i : Fin k)
    (e : complete_graph_edges n)
    (he : e ∈ toothCrossEdgeFinset handle teeth i) :
    e ∈ (edgeBoundary handle) := by
  -- A tooth cross edge has one endpoint in `handle` and the other outside `handle`.
  rcases (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).1 he with h | h
  · exact (mem_edgeBoundary_iff_out_endpoints handle e).2
      (Or.inr ⟨h.2.2.2, h.2.1⟩)
  · exact (mem_edgeBoundary_iff_out_endpoints handle e).2
      (Or.inl ⟨h.2.2.2, h.2.1⟩)

/-- If the same edge is a tooth cross edge for two different teeth,
then those tooth indices are equal. -/
private theorem toothCrossEdgeFinset_index_unique
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    {i j : Fin k}
    (hij : i ≠ j)
    {e : complete_graph_edges n}
    (hi : e ∈ toothCrossEdgeFinset handle teeth i)
    (hj : e ∈ toothCrossEdgeFinset handle teeth j) :
    False := by
  have hleft_i : e.1.out.1 ∈ teeth i := by
    rcases (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).1 hi with h | h
    · exact h.1
    · exact h.2.2.1
  have hleft_j : e.1.out.1 ∈ teeth j := by
    rcases (mem_toothCrossEdgeFinset_iff_endpoints handle teeth j e).1 hj with h | h
    · exact h.1
    · exact h.2.2.1
  exact (Finset.disjoint_left.mp (hcomb.pairwise_disjoint hij) hleft_i hleft_j).elim

/-- The tooth induced-edge sum splits into the outside-handle part,
the inside-handle part, and the cross edges between them. -/
private theorem toothInducedEdgeSum_eq_diff_add_inter_add_cross
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (i : Fin k)
    (x : complete_graph_edges n → ℝ) :
    Finset.sum (inducedEdges (teeth i)) x =
      Finset.sum (inducedEdges (teeth i \ handle)) x +
        Finset.sum (inducedEdges (teeth i ∩ handle)) x +
          Finset.sum (toothCrossEdgeFinset handle teeth i) x := by
  -- Classify tooth edges by whether their endpoints lie outside, inside, or across the handle.
  calc
    Finset.sum (inducedEdges (teeth i)) x =
        ∑ e : complete_graph_edges n, if e ∈ inducedEdges (teeth i) then x e else 0 := by
          simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ e : complete_graph_edges n,
          ((if e ∈ inducedEdges (teeth i \ handle) then x e else 0) +
            (if e ∈ inducedEdges (teeth i ∩ handle) then x e else 0) +
              (if e ∈ toothCrossEdgeFinset handle teeth i then x e else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hind : e ∈ inducedEdges (teeth i)
          · rcases (mem_inducedEdges_iff (teeth i) e).1 hind with ⟨h₁, h₂⟩
            by_cases hh₁ : e.1.out.1 ∈ handle
            · by_cases hh₂ : e.1.out.2 ∈ handle
              · have hinter : e ∈ inducedEdges (teeth i ∩ handle) := by
                  rw [mem_induced_edge_finset_inter_iff]
                  exact ⟨h₁, hh₁, h₂, hh₂⟩
                have hnotdiff : e ∉ inducedEdges (teeth i \ handle) := by
                  intro hdiff
                  exact (((mem_induced_edge_finset_sdiff_iff (teeth i) handle e).1 hdiff).2.1) hh₁
                have hnotcross : e ∉ toothCrossEdgeFinset handle teeth i := by
                  intro hcross
                  rcases (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).1 hcross with h | h
                  · exact h.2.1 hh₁
                  · exact h.2.1 hh₂
                simp [hind, hinter, hnotdiff, hnotcross]
              · have hcross : e ∈ toothCrossEdgeFinset handle teeth i := by
                  exact (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).2
                    (Or.inr ⟨h₂, hh₂, h₁, hh₁⟩)
                have hnotdiff : e ∉ inducedEdges (teeth i \ handle) := by
                  intro hdiff
                  exact (((mem_induced_edge_finset_sdiff_iff (teeth i) handle e).1 hdiff).2.1) hh₁
                have hnotinter : e ∉ inducedEdges (teeth i ∩ handle) := by
                  intro hinter
                  exact hh₂ (((mem_induced_edge_finset_inter_iff (teeth i) handle e).1 hinter).2.2.2)
                simp [hind, hcross, hnotdiff, hnotinter]
            · by_cases hh₂ : e.1.out.2 ∈ handle
              · have hcross : e ∈ toothCrossEdgeFinset handle teeth i := by
                  exact (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).2
                    (Or.inl ⟨h₁, hh₁, h₂, hh₂⟩)
                have hnotdiff : e ∉ inducedEdges (teeth i \ handle) := by
                  intro hdiff
                  exact (((mem_induced_edge_finset_sdiff_iff (teeth i) handle e).1 hdiff).2.2.2) hh₂
                have hnotinter : e ∉ inducedEdges (teeth i ∩ handle) := by
                  intro hinter
                  exact hh₁ (((mem_induced_edge_finset_inter_iff (teeth i) handle e).1 hinter).2.1)
                simp [hind, hcross, hnotdiff, hnotinter]
              · have hdiff : e ∈ inducedEdges (teeth i \ handle) := by
                  rw [mem_induced_edge_finset_sdiff_iff]
                  exact ⟨h₁, hh₁, h₂, hh₂⟩
                have hnotinter : e ∉ inducedEdges (teeth i ∩ handle) := by
                  intro hinter
                  exact hh₁ (((mem_induced_edge_finset_inter_iff (teeth i) handle e).1 hinter).2.1)
                have hnotcross : e ∉ toothCrossEdgeFinset handle teeth i := by
                  intro hcross
                  rcases (mem_toothCrossEdgeFinset_iff_endpoints handle teeth i e).1 hcross with h | h
                  · exact hh₂ h.2.2.2
                  · exact hh₁ h.2.2.2
                simp [hind, hdiff, hnotinter, hnotcross]
          · have hnotdiff : e ∉ inducedEdges (teeth i \ handle) := by
              intro hdiff
              exact hind ((mem_inducedEdges_iff (teeth i) e).2
                ⟨((mem_induced_edge_finset_sdiff_iff (teeth i) handle e).1 hdiff).1,
                  ((mem_induced_edge_finset_sdiff_iff (teeth i) handle e).1 hdiff).2.2.1⟩)
            have hnotinter : e ∉ inducedEdges (teeth i ∩ handle) := by
              intro hinter
              exact hind ((mem_inducedEdges_iff (teeth i) e).2
                ⟨((mem_induced_edge_finset_inter_iff (teeth i) handle e).1 hinter).1,
                  ((mem_induced_edge_finset_inter_iff (teeth i) handle e).1 hinter).2.2.1⟩)
            have hnotcross : e ∉ toothCrossEdgeFinset handle teeth i := by
              intro hcross
              exact hind (mem_induced_edge_finset_of_mem_toothCrossEdge handle teeth i e hcross)
            simp [hind, hnotdiff, hnotinter, hnotcross]
    _ =
        Finset.sum (inducedEdges (teeth i \ handle)) x +
          Finset.sum (inducedEdges (teeth i ∩ handle)) x +
            Finset.sum (toothCrossEdgeFinset handle teeth i) x := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The total tour sum on the tooth cross edges is controlled by the
handle cut because each such edge is a unique handle-crossing tour edge. -/
private theorem crossEdgeSum_le_handleSubtourOnTour
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin k,
        Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) ≤
      subtourValue handle (hamiltonian_tour_incidence_vector σ) := by
  classical
  -- Rewrite the tooth cross-edge sums as a single sum over `δ(handle)`, then use the uniqueness
  -- of the tooth index attached to each cross edge.
  have hrewrite :
      ∑ i : Fin k,
          Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) =
        Finset.sum (edgeBoundary handle) (fun e ↦
          ∑ i : Fin k,
            if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
            else 0) := by
    calc
      ∑ i : Fin k,
          Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) =
          ∑ i : Fin k,
            Finset.sum (edgeBoundary handle)
              (fun e ↦
                if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
                else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            calc
              Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) =
                  ∑ e : complete_graph_edges n,
                    if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
                    else 0 := by
                      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              _ =
                  Finset.sum (edgeBoundary handle)
                    (fun e ↦
                      if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
                      else 0) := by
                    have hfilter :
                        Finset.univ.filter
                            (fun e : complete_graph_edges n ↦ e ∈ toothCrossEdgeFinset handle teeth i) =
                          (edgeBoundary handle).filter
                            (fun e : complete_graph_edges n ↦ e ∈ toothCrossEdgeFinset handle teeth i) := by
                      ext e
                      constructor
                      · intro he
                        rw [Finset.mem_filter] at he ⊢
                        refine ⟨?_, ?_⟩
                        · simpa using mem_edge_boundary_finset_of_mem_toothCrossEdge handle teeth i e he.2
                        · exact he.2
                      · intro he
                        rw [Finset.mem_filter] at he ⊢
                        exact ⟨by simp, he.2⟩
                    calc
                      (∑ e : complete_graph_edges n,
                          if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
                          else 0) =
                          (Finset.univ.filter
                              (fun e : complete_graph_edges n ↦ e ∈ toothCrossEdgeFinset handle teeth i)).sum
                            (hamiltonian_tour_incidence_vector σ) := by
                              rw [Finset.sum_filter]
                      _ =
                          ((edgeBoundary handle).filter
                              (fun e : complete_graph_edges n ↦ e ∈ toothCrossEdgeFinset handle teeth i)).sum
                            (hamiltonian_tour_incidence_vector σ) := by
                              rw [hfilter]
                      _ =
                          Finset.sum (edgeBoundary handle)
                            (fun e ↦
                              if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
                              else 0) := by
                              rw [Finset.sum_filter]
      _ = Finset.sum (edgeBoundary handle) (fun e ↦
            ∑ i : Fin k,
              if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
              else 0) := by
            rw [Finset.sum_comm]
  have hpointwise :
      ∀ e ∈ (edgeBoundary handle),
        (∑ i : Fin k,
            if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
            else 0) ≤
          hamiltonian_tour_incidence_vector σ e := by
    intro e he
    by_cases hex : ∃ i : Fin k, e ∈ toothCrossEdgeFinset handle teeth i
    · rcases hex with ⟨i, hi⟩
      have hunique : ∀ j : Fin k, e ∈ toothCrossEdgeFinset handle teeth j → j = i := by
        intro j hj
        by_contra hji
        exact toothCrossEdgeFinset_index_unique handle teeth hcomb
          (fun hij => hji hij.symm) hi hj
      have hsum :
          (∑ i' : Fin k,
              if e ∈ toothCrossEdgeFinset handle teeth i' then hamiltonian_tour_incidence_vector σ e
              else 0) =
            hamiltonian_tour_incidence_vector σ e := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hnot : e ∉ toothCrossEdgeFinset handle teeth j := by
            intro hj'
            exact hji (hunique j hj')
          simp [hnot]
        · intro hiuniv
          exact False.elim (hiuniv (Finset.mem_univ i))
      simp [hsum]
    · have hnone : ∀ i : Fin k, e ∉ toothCrossEdgeFinset handle teeth i := by
        intro i hi
        exact hex ⟨i, hi⟩
      by_cases htour : e ∈ hamiltonian_tour_edge_finset σ
      · simp [hnone, hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge, htour]
      · simp [hnone, hamiltonian_tour_incidence_vector, is_hamiltonian_tour_edge, htour]
  calc
    ∑ i : Fin k,
        Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) =
        Finset.sum (edgeBoundary handle) (fun e ↦
          ∑ i : Fin k,
            if e ∈ toothCrossEdgeFinset handle teeth i then hamiltonian_tour_incidence_vector σ e
            else 0) := hrewrite
    _ ≤ Finset.sum (edgeBoundary handle) (hamiltonian_tour_incidence_vector σ) := by
          exact Finset.sum_le_sum hpointwise
    _ = subtourValue handle (hamiltonian_tour_incidence_vector σ) := by
          rw [subtourValue_eq_sum]

/-- A comb has at least three vertices. -/
private theorem comb_three_le_n
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth) :
    3 ≤ n := by
  have hk : 3 ≤ k := hcomb.three_le_card
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  rcases hcomb.inter_nonempty i0 with ⟨v0, hv0⟩
  rcases hcomb.inter_nonempty i1 with ⟨v1, hv1⟩
  rcases hcomb.inter_nonempty i2 with ⟨v2, hv2⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  have hi02 : i0 ≠ i2 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i2] at hval
  have hi12 : i1 ≠ i2 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i1, i2] at hval
  have hv01 : v0 ≠ v1 := by
    intro h
    exact (Finset.disjoint_left.mp (hcomb.pairwise_disjoint hi01)
      (Finset.mem_inter.mp hv0).1 (h ▸ (Finset.mem_inter.mp hv1).1)).elim
  have hv02 : v0 ≠ v2 := by
    intro h
    exact (Finset.disjoint_left.mp (hcomb.pairwise_disjoint hi02)
      (Finset.mem_inter.mp hv0).1 (h ▸ (Finset.mem_inter.mp hv2).1)).elim
  have hv12 : v1 ≠ v2 := by
    intro h
    exact (Finset.disjoint_left.mp (hcomb.pairwise_disjoint hi12)
      (Finset.mem_inter.mp hv1).1 (h ▸ (Finset.mem_inter.mp hv2).1)).elim
  have hcard : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by
    simp [hv01, hv02, hv12]
  have hle :
      3 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [← hcard]
    exact Finset.card_le_card (by simp)
  simpa using hle

/-- Every tooth index has a different companion tooth index because
a comb has at least three teeth. -/
private theorem comb_exists_other_tooth
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (i : Fin k) :
    ∃ j : Fin k, j ≠ i := by
  have hk : 3 ≤ k := hcomb.three_le_card
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  by_cases hi0 : i = i0
  · refine ⟨i1, ?_⟩
    intro h
    exact hi10 (h.trans hi0)
  · exact ⟨i0, fun h ↦ hi0 h.symm⟩

/-- Every tooth is a proper subset of the full vertex set. -/
private theorem tooth_card_lt_n
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (i : Fin k) :
    (teeth i).card < n := by
  rcases comb_exists_other_tooth (handle := handle) (teeth := teeth) hcomb i with ⟨j, hj⟩
  rcases hcomb.inter_nonempty j with ⟨v, hvj⟩
  have hvj_tooth : v ∈ teeth j := (Finset.mem_inter.mp hvj).1
  have hv_not_mem : v ∉ teeth i := by
    intro hvi
    exact (Finset.disjoint_left.mp (hcomb.pairwise_disjoint hj) hvj_tooth hvi).elim
  simpa using Finset.card_lt_univ_of_notMem (s := teeth i) hv_not_mem

/-- The handle part of a tooth is also a proper subset of `Fin n`. -/
private theorem tooth_inter_card_lt_n
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (i : Fin k) :
    (teeth i ∩ handle).card < n := by
  exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left)
    (tooth_card_lt_n handle teeth hcomb i)

/-- The outside-handle part of a tooth is also a proper subset of
`Fin n`. -/
private theorem tooth_diff_card_lt_n
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (i : Fin k) :
    (teeth i \ handle).card < n := by
  exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
    (tooth_card_lt_n handle teeth hcomb i)

/-- On a Hamiltonian tour, the induced-edge sum of one tooth is at
most `|tooth| - 3/2` plus half of its tooth-cross contribution. -/
private theorem toothInducedEdge_sub_halfCross_le_card_sub_threeHalves_onTour
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (i : Fin k) :
    Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) -
        Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) / 2 ≤
      ((teeth i).card : ℝ) - (3 : ℝ) / 2 := by
  -- Apply the generic `|S| - 1` bound to the whole tooth, its outside-handle part, and its
  -- inside-handle part, then combine them with the tooth-edge decomposition.
  have htooth_nonempty : (teeth i).Nonempty := by
    rcases hcomb.inter_nonempty i with ⟨v, hv⟩
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩
  have htooth :
      Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) ≤
        ((teeth i).card : ℝ) - 1 :=
    hamiltonianTourInducedEdgeSum_le_card_sub_one hn (teeth i) σ htooth_nonempty
      (tooth_card_lt_n handle teeth hcomb i)
  have hdiff :
      Finset.sum (inducedEdges (teeth i \ handle)) (hamiltonian_tour_incidence_vector σ) ≤
        ((teeth i \ handle).card : ℝ) - 1 :=
    hamiltonianTourInducedEdgeSum_le_card_sub_one hn (teeth i \ handle) σ (hcomb.diff_nonempty i)
      (tooth_diff_card_lt_n handle teeth hcomb i)
  have hinter :
      Finset.sum (inducedEdges (teeth i ∩ handle)) (hamiltonian_tour_incidence_vector σ) ≤
        ((teeth i ∩ handle).card : ℝ) - 1 :=
    hamiltonianTourInducedEdgeSum_le_card_sub_one hn (teeth i ∩ handle) σ (hcomb.inter_nonempty i)
      (tooth_inter_card_lt_n handle teeth hcomb i)
  have hdecomp :=
    toothInducedEdgeSum_eq_diff_add_inter_add_cross handle teeth i (hamiltonian_tour_incidence_vector σ)
  have hcardsplit :
      ((teeth i \ handle).card : ℝ) + ((teeth i ∩ handle).card : ℝ) = ((teeth i).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter (teeth i) handle)
  linarith

/-- The comb inequality holds directly on each Hamiltonian-tour
generator. -/
private theorem combGeneratorBoundOnTour
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth)
    (σ : Equiv.Perm (Fin n)) :
    combCoefficient handle teeth ⬝ᵥ hamiltonian_tour_incidence_vector σ ≤
      combRhs handle teeth := by
  -- Combine the degree identity for the handle with the tooth bounds and the bound on cross edges.
  have hn : 3 ≤ n := comb_three_le_n handle teeth hcomb
  have hx_degree :
      hamiltonian_tour_incidence_vector σ ∈ travelingSalesmanDegreeConstraintSet n :=
    hamiltonianTourIncidenceVector_mem_degreeConstraintSet hn σ
  have hhandle :
      Finset.sum (inducedEdges handle) (hamiltonian_tour_incidence_vector σ) =
        (handle.card : ℝ) -
          subtourValue handle (hamiltonian_tour_incidence_vector σ) / 2 :=
    inducedEdgeSum_eq_card_sub_half_subtour handle hx_degree
  have htooth :
      ∀ i : Fin k,
        Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) -
            Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) / 2 ≤
          ((teeth i).card : ℝ) - (3 : ℝ) / 2 := by
    intro i
    exact toothInducedEdge_sub_halfCross_le_card_sub_threeHalves_onTour handle teeth hcomb hn σ i
  have hcross :
      ∑ i : Fin k,
          Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) / 2 ≤
        subtourValue handle (hamiltonian_tour_incidence_vector σ) / 2 := by
    simpa [div_eq_mul_inv, Finset.sum_mul] using
      (div_le_div_of_nonneg_right
        (crossEdgeSum_le_handleSubtourOnTour handle teeth hcomb σ) (by norm_num : (0 : ℝ) ≤ 2))
  have hsum_teeth :
      ∑ i : Fin k, Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) ≤
        ∑ i : Fin k, ((teeth i).card : ℝ) - (3 : ℝ) * k / 2 +
          subtourValue handle (hamiltonian_tour_incidence_vector σ) / 2 := by
    have hpre :
        ∑ i : Fin k, Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) ≤
          ∑ i : Fin k,
            (((teeth i).card : ℝ) - (3 : ℝ) / 2 +
              Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) / 2) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      linarith [htooth i]
    have hsplit :
        (∑ i : Fin k,
            (((teeth i).card : ℝ) - (3 : ℝ) / 2 +
              Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) / 2)) =
          ∑ i : Fin k, ((teeth i).card : ℝ) - (3 : ℝ) * k / 2 +
            ∑ i : Fin k,
              Finset.sum (toothCrossEdgeFinset handle teeth i) (hamiltonian_tour_incidence_vector σ) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hconst : (∑ _i : Fin k, ((3 : ℝ) / 2)) = (3 : ℝ) * k / 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      linarith
    linarith
  have hcombDot :
      combCoefficient handle teeth ⬝ᵥ hamiltonian_tour_incidence_vector σ =
        Finset.sum (inducedEdges handle) (hamiltonian_tour_incidence_vector σ) +
          ∑ i : Fin k,
            Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) :=
    combCoefficient_dot handle teeth
      (hamiltonian_tour_incidence_vector σ)
  let totalCard : ℕ := handle.card + ∑ i : Fin k, (teeth i).card
  have hbound :
      combCoefficient handle teeth ⬝ᵥ hamiltonian_tour_incidence_vector σ ≤
        (totalCard : ℝ) - (3 : ℝ) * k / 2 := by
    dsimp [totalCard]
    push_cast
    calc
      combCoefficient handle teeth ⬝ᵥ hamiltonian_tour_incidence_vector σ =
          Finset.sum (inducedEdges handle) (hamiltonian_tour_incidence_vector σ) +
            ∑ i : Fin k,
              Finset.sum (inducedEdges (teeth i)) (hamiltonian_tour_incidence_vector σ) := hcombDot
      _ ≤
          ((handle.card : ℝ) -
              subtourValue handle (hamiltonian_tour_incidence_vector σ) / 2) +
            (∑ i : Fin k, ((teeth i).card : ℝ) - (3 : ℝ) * k / 2 +
              subtourValue handle (hamiltonian_tour_incidence_vector σ) / 2) := by
            exact add_le_add hhandle.le hsum_teeth
      _ = (handle.card : ℝ) + ∑ i : Fin k, ((teeth i).card : ℝ) - (3 : ℝ) * k / 2 := by
            ring
  have hcombDotNat :
      ∃ m : ℕ,
        combCoefficient handle teeth ⬝ᵥ hamiltonian_tour_incidence_vector σ = (m : ℝ) := by
    refine ⟨(inducedEdges handle ∩ hamiltonian_tour_edge_finset σ).card +
        ∑ i : Fin k, (inducedEdges (teeth i) ∩ hamiltonian_tour_edge_finset σ).card, ?_⟩
    rw [hcombDot]
    simp_rw [edgeIndicatorSum_eq_card_inter_of_tour]
    norm_num [Nat.cast_add, Nat.cast_sum]
  rcases hcomb.odd_card with ⟨t, rfl⟩
  rcases hcombDotNat with ⟨m, hm⟩
  have hbound' :
      (m : ℝ) ≤ (totalCard : ℝ) - (3 : ℝ) * (2 * t + 1) / 2 := by
    simpa [hm] using hbound
  have htotal_ge : 3 * t + 2 ≤ totalCard := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
    by_contra hlt
    have hle : totalCard ≤ 3 * t + 1 := by omega
    have hle' : (totalCard : ℝ) ≤ 3 * (t : ℝ) + 1 := by
      exact_mod_cast hle
    nlinarith [hbound', hm_nonneg, hle']
  have hm_nat :
      m ≤ totalCard - (3 * t + 2) := by
    by_contra hm_nat
    have hm_lt : totalCard - (3 * t + 2) < m := Nat.lt_of_not_ge hm_nat
    have hm_succ : totalCard - (3 * t + 1) ≤ m := by
      omega
    have hm_succ' : (totalCard : ℝ) - (3 * t + 1 : ℕ) ≤ (m : ℝ) := by
      have hA1 : 3 * t + 1 ≤ totalCard := by omega
      have hm_succ_nat : (((totalCard - (3 * t + 1) : ℕ) : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hm_succ
      simpa [Nat.cast_sub hA1] using hm_succ_nat
    push_cast at hm_succ'
    nlinarith [hbound', hm_succ']
  rw [hm, combRhs]
  have hrhs :
      (((3 : ℕ) * (2 * t + 1) + 1) / 2 : ℕ) = 3 * t + 2 := by
    omega
  rw [hrhs]
  have hm_nat' : (m : ℝ) ≤ (((totalCard - (3 * t + 2) : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast hm_nat
  simpa [totalCard, Nat.cast_sub htotal_ge, Nat.cast_add, Nat.cast_sum] using hm_nat'

/-- The comb halfspace is the preimage of `Set.Iic` under the
dot-product functional defined by `combCoefficient handle teeth`. -/
private lemma combHalfspace_eq_linearPreimage
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n)) :
    ({x : complete_graph_edges n → ℝ |
        combCoefficient handle teeth ⬝ᵥ x ≤ combRhs handle teeth} :
        Set (complete_graph_edges n → ℝ)) =
      dotProductEquiv ℝ _ (combCoefficient handle teeth) ⁻¹' Set.Iic (combRhs handle teeth) := by
  -- This is the canonical dot-product halfspace rewrite.
  ext x
  simp

/-- If the handle and teeth form a comb, their weighted edge inequality is valid
on the traveling salesman polytope. -/
theorem comb_isValidInequality
    (handle : Finset (Fin n))
    (teeth : Fin k → Finset (Fin n))
    (hcomb : IsComb handle teeth) :
    is_valid_inequality
      (travelingSalesmanPolytope n)
      (combCoefficient handle teeth)
      (combRhs handle teeth) := by
  classical
  -- The tour bound lifts to the convex hull because its halfspace is convex.
  rw [is_valid_inequality_iff]
  intro x hx
  let halfspace : Set (complete_graph_edges n → ℝ) :=
    {y | combCoefficient handle teeth ⬝ᵥ y ≤ combRhs handle teeth}
  have hhalfspace_eq :
      halfspace = dotProductEquiv ℝ _ (combCoefficient handle teeth) ⁻¹' Set.Iic (combRhs handle teeth) := by
    -- Use the canonical linear-halfspace presentation of the comb inequality.
    simpa [halfspace] using combHalfspace_eq_linearPreimage handle teeth
  have hhalfspace_convex : Convex ℝ halfspace := by
    -- Convexity follows by pulling back the convex ray `Set.Iic` along the dot-product map.
    rw [hhalfspace_eq]
    exact (convex_Iic (combRhs handle teeth)).linear_preimage _
  have hpoly_subset : travelingSalesmanPolytope n ⊆ halfspace := by
    -- It is enough to verify the inequality on the Hamiltonian-tour generators of the polytope.
    rw [travelingSalesmanPolytope_eq_convexHull]
    refine convexHull_min ?_ hhalfspace_convex
    rintro y ⟨σ, rfl⟩
    exact combGeneratorBoundOnTour handle teeth hcomb σ
  exact hpoly_subset hx

end TravelingSalesmanPolytope
