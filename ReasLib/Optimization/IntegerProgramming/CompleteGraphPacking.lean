/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.PairwisePacking
public import ReasLib.Optimization.IntegerProgramming.StableSetRelaxations
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Packing relaxations for complete graphs

The edge relaxation uses pairwise packing inequalities, the triangle
relaxation bounds each sum over three distinct vertices by one, and the
clique relaxation is the simplex of nonnegative vectors with total sum at most
one. On five vertices these sets are nested, with the triangle relaxation
between the simplex and the edge relaxation. The binary points of the edge
relaxation are the origin and the coordinate unit vectors, whose convex hull
is the clique relaxation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 10.
-/

open scoped BigOperators

@[expose] public section

namespace CompleteGraphPacking

/-- The one-round triangle-clique relaxation `x ≥ 0`, `x_i + x_j + x_k ≤ 1` for all pairwise
distinct `i`, `j`, `k`. -/
def triangleRelaxation {n : ℕ} : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin n, 0 ≤ x i) ∧
      ∀ ⦃i j k : Fin n⦄,
        i ≠ j → i ≠ k → j ≠ k → x i + x j + x k ≤ 1}

/-- Membership in `triangleRelaxation` is exactly nonnegativity together
with the triangle-clique inequalities `x_i + x_j + x_k ≤ 1`. -/
theorem mem_triangleRelaxation_iff {n : ℕ}
    (x : Fin n → ℝ) :
    x ∈ triangleRelaxation ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ ⦃i j k : Fin n⦄,
          i ≠ j → i ≠ k → j ≠ k → x i + x j + x k ≤ 1 :=
  Iff.rfl

/-- The complete-graph edge relaxation consists of nonnegative vectors satisfying
`x i + x j ≤ 1` for every distinct pair `i, j`. -/
lemma mem_edge_relaxation_iff {n : ℕ}
    (x : Fin n → ℝ) :
    x ∈ Q(SimpleGraph.completeGraph (Fin n)) ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ ⦃i j : Fin n⦄, i ≠ j → x i + x j ≤ 1 := by
  rw [_root_.mem_edge_relaxation_iff]
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro i j hij
    -- On the complete graph, every distinct pair is an edge.
    exact hx.2 (by simpa [SimpleGraph.top_adj] using hij)
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro i j hij
    -- Complete-graph adjacency is inequality of vertices.
    have hne : i ≠ j := by
      simpa [SimpleGraph.top_adj] using hij
    exact hx.2 hne

/-- The edge relaxation of the complete graph agrees with the pairwise packing polyhedron,
which imposes the pairwise inequalities for `i < j`. -/
lemma mem_edge_relaxation_iff_mem_polyhedron {n : ℕ}
    (x : Fin n → ℝ) :
    x ∈ Q(SimpleGraph.completeGraph (Fin n)) ↔ x ∈ PairwisePacking.polyhedron n := by
  rw [mem_edge_relaxation_iff, PairwisePacking.mem_polyhedron_iff]
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro i j hij
    -- Ordered pairs suffice to describe the `i < j` half of the symmetric pairwise system.
    exact hx.2 hij.ne
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
    · exact hx.2 hij_lt
    · simpa [add_comm] using hx.2 hij_gt

/-- The complete-graph edge relaxation is convex because its defining inequalities are linear. -/
lemma convex_edge_relaxation {n : ℕ} :
    Convex ℝ (Q(SimpleGraph.completeGraph (Fin n))) := by
  intro x hx y hy a b ha hb hab
  rw [mem_edge_relaxation_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · intro i
    -- Nonnegativity is preserved by nonnegative convex weights.
    have hx' := hx.1 i
    have hy' := hy.1 i
    simpa [Pi.smul_apply, Pi.add_apply] using
      add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
  · intro i j hij
    -- The pairwise bounds are preserved termwise under convex combinations.
    have hsum :
        (a • x + b • y) i + (a • x + b • y) j =
          a * (x i + x j) + b * (y i + y j) := by
      calc
        (a • x + b • y) i + (a • x + b • y) j
            = (a * x i + b * y i) + (a * x j + b * y j) := by
                simp [Pi.smul_apply, Pi.add_apply]
        _ = a * (x i + x j) + b * (y i + y j) := by
              ring
    rw [hsum]
    nlinarith [hx.2 hij, hy.2 hij, ha, hb, hab]

/-- A comparison vertex in `Fin 5`, chosen as `1` at vertex `0` and `0` at every other vertex. -/
private def alternateVertex (i : Fin 5) : Fin 5 :=
  if i = 0 then 1 else 0

/-- The comparison vertex `alternateVertex i` is distinct from `i`. -/
private lemma alternateVertex_ne (i : Fin 5) :
    alternateVertex i ≠ i := by
  by_cases hi : i = 0
  · subst hi
    simp [alternateVertex]
  · simp [alternateVertex, hi, eq_comm]

/-- Any distinct pair of vertices in `Fin 5` admits a third vertex different from both. -/
private lemma exists_third_vertex
    (i j : Fin 5)
    (_hij : i ≠ j) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by
  simpa using Fin.exists_ne_and_ne_of_two_lt i j (by decide : 2 < 5)

/-- Every point of the five-vertex complete-graph edge relaxation lies in the unit box. -/
lemma edge_relaxation_subset_unitBox :
    Q(SimpleGraph.completeGraph (Fin 5)) ⊆ prefix_unit_box (Nat.le_refl 5) := by
  intro x hx
  rw [mem_prefix_unit_box_iff]
  rw [mem_edge_relaxation_iff] at hx
  intro i
  refine ⟨hx.1 i, ?_⟩
  -- Compare `x i` with a distinct coordinate to upgrade nonnegativity to the upper bound `x i ≤ 1`.
  have hpair : x i + x (alternateVertex i) ≤ 1 := by
    exact hx.2 (alternateVertex_ne i).symm
  have halt_nonneg : 0 ≤ x (alternateVertex i) := hx.1 (alternateVertex i)
  have hi_le : x i ≤ 1 := by
    linarith
  simpa using hi_le

/-- The complete-graph clique relaxation consists of nonnegative vectors with total sum at most one. -/
lemma mem_clique_relaxation_iff {n : ℕ}
    (x : Fin n → ℝ) :
    x ∈ K(SimpleGraph.completeGraph (Fin n)) ↔ (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1 := by
  rw [_root_.mem_clique_relaxation_iff]
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hunivClique :
        (SimpleGraph.completeGraph (Fin n)).IsClique (Finset.univ : Finset (Fin n)) := by
      rw [SimpleGraph.isClique_iff]
      intro i hi j hj hij
      simpa [SimpleGraph.top_adj] using hij
    -- The maximal clique `Finset.univ` already yields the full simplex inequality.
    simpa using hx.2 Finset.univ hunivClique
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro K hK
    -- Every smaller clique sum is bounded by the full nonnegative sum.
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hx.1 i).trans hx.2

/-- The complete-graph clique relaxation is convex after
normalization to the simplex inequality. -/
lemma convex_clique_relaxation {n : ℕ} :
    Convex ℝ (K(SimpleGraph.completeGraph (Fin n))) := by
  intro x hx y hy a b ha hb hab
  rw [mem_clique_relaxation_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · intro i
    -- Coordinatewise nonnegativity is preserved by the convex weights.
    have hx' := hx.1 i
    have hy' := hy.1 i
    simpa [Pi.smul_apply, Pi.add_apply] using
      add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
  · -- The full-sum inequality is linear in the point coordinates.
    have hsum :
        ∑ i : Fin n, (a • x + b • y) i = a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i := by
      simp [Pi.smul_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    nlinarith [hx.2, hy.2, ha, hb, hab]

/-- On five vertices, the triangle-clique inequalities and nonnegativity imply the
complete-graph edge inequalities. -/
lemma triangleRelaxation_subset_edge_relaxation :
    triangleRelaxation ⊆ Q(SimpleGraph.completeGraph (Fin 5)) := by
  intro x hx
  rw [mem_triangleRelaxation_iff] at hx
  rw [mem_edge_relaxation_iff]
  refine ⟨hx.1, ?_⟩
  intro i j hij
  obtain ⟨k, hik, hkj⟩ := exists_third_vertex i j hij
  have htriple : x i + x j + x k ≤ 1 := hx.2 hij hik.symm hkj.symm
  have hk_nonneg : 0 ≤ x k := hx.1 k
  linarith

/-- The finite set consisting of the origin and all coordinate unit vectors. -/
noncomputable def zeroUnitVertices {n : ℕ} : Finset (Fin n → ℝ) :=
  insert 0 (Finset.univ.image fun i : Fin n ↦ Pi.single i (1 : ℝ))

/-- Membership in the vertex finset means being either the origin or a
coordinate unit vector. -/
lemma mem_zeroUnitVertices_iff {n : ℕ}
    (x : Fin n → ℝ) :
    x ∈ zeroUnitVertices ↔ x = 0 ∨ ∃ i : Fin n, x = Pi.single i (1 : ℝ) := by
  simp [zeroUnitVertices, eq_comm]

/-- The binary points of the complete-graph edge relaxation are zero and the coordinate unit vectors. -/
lemma mem_zeroOnePoints_edge_relaxation_iff {n : ℕ}
    (x : Fin n → ℝ) :
    x ∈ zero_one_points (Nat.le_refl n) Q(SimpleGraph.completeGraph (Fin n)) ↔
      x = 0 ∨ ∃ i : Fin n, x = Pi.single i (1 : ℝ) := by
  rw [mem_zero_one_points_iff]
  constructor
  · rintro ⟨hxQ, hx01⟩
    rw [mem_edge_relaxation_iff] at hxQ
    by_cases hzero : ∀ i : Fin n, x i = 0
    · left
      funext i
      exact hzero i
    · push Not at hzero
      rcases hzero with ⟨i, hi_nonzero⟩
      have hi_one : x i = 1 := by
        rcases hx01 i with hi_zero | hi_one
        · exact False.elim (hi_nonzero hi_zero)
        · simpa using hi_one
      right
      refine ⟨i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji
        simp [hi_one]
      · have hpair : x i + x j ≤ 1 := hxQ.2 (by exact fun h => hji h.symm)
        rcases hx01 j with hj_zero | hj_one
        · have hxj_zero : x j = 0 := by
            simpa using hj_zero
          simp [hji, hxj_zero]
        · exfalso
          have hxj_one : x j = 1 := by
            simpa using hj_one
          linarith [hpair, hi_one, hxj_one]
  · intro hx
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_edge_relaxation_iff]
        constructor
        · intro j
          simp
        · intro j k hjk
          simp
      · intro j
        simp
    · refine ⟨?_, ?_⟩
      · rw [mem_edge_relaxation_iff]
        constructor
        · intro j
          by_cases hji : j = i
          · subst hji
            simp
          · simp [hji]
        · intro j k hjk
          by_cases hji : j = i
          · subst j
            by_cases hki : k = i
            · exact False.elim (hjk hki.symm)
            · simp [hki]
          · by_cases hki : k = i
            · subst k
              simp [hji]
            · simp [hji, hki]
      · intro j
        by_cases hji : j = i
        · subst hji
          simp
        · simp [hji]

/-- The convex hull of the binary points of the five-vertex complete-graph edge relaxation is
the clique relaxation, the nonnegative simplex with total coordinate sum at most one. -/
theorem convexHull_zeroOnePoints_eq_clique_relaxation :
    convexHull ℝ (zero_one_points (Nat.le_refl 5) Q(SimpleGraph.completeGraph (Fin 5))) =
      K(SimpleGraph.completeGraph (Fin 5)) :=
  by
    have hvertices :
        zero_one_points (Nat.le_refl 5) Q(SimpleGraph.completeGraph (Fin 5)) =
          (↑(zeroUnitVertices : Finset (Fin 5 → ℝ)) : Set (Fin 5 → ℝ)) := by
      ext x
      rw [mem_zeroOnePoints_edge_relaxation_iff]
      simpa using (mem_zeroUnitVertices_iff x).symm
    rw [hvertices]
    apply Set.Subset.antisymm
    · -- The six binary points all satisfy the simplex inequalities of the clique relaxation.
      refine convexHull_min ?_ convex_clique_relaxation
      intro x hx
      have hx' : x = 0 ∨ ∃ i : Fin 5, x = Pi.single i (1 : ℝ) := by
        simpa using (mem_zeroUnitVertices_iff x).1 hx
      clear hx
      rcases hx' with rfl | ⟨i, rfl⟩
      · rw [mem_clique_relaxation_iff]
        constructor
        · intro j
          simp
        · simp
      · rw [mem_clique_relaxation_iff]
        constructor
        · intro j
          by_cases hji : j = i
          · subst hji
            simp
          · simp [hji]
        · simp
    · intro x hx
      rw [mem_clique_relaxation_iff] at hx
      let w : (Fin 5 → ℝ) → ℝ := fun y ↦
        if y = 0 then 1 - ∑ i : Fin 5, x i
        else ∑ i : Fin 5, if y = Pi.single i (1 : ℝ) then x i else 0
      have hsingle_ne_zero :
          ∀ i : Fin 5, (Pi.single i (1 : ℝ) : Fin 5 → ℝ) ≠ 0 := by
        intro i hzero
        have hvalue := congrFun hzero i
        simp at hvalue
      have hsingle_injective :
          Function.Injective (fun i : Fin 5 ↦ (Pi.single i (1 : ℝ) : Fin 5 → ℝ)) := by
        intro i j hij
        by_cases hji : j = i
        · exact hji.symm
        · have hvalue := congrFun hij i
          simp [hji] at hvalue
      have hw_zero : w 0 = 1 - ∑ i : Fin 5, x i := by
        simp [w]
      have hw_single :
          ∀ i : Fin 5, w (Pi.single i (1 : ℝ)) = x i := by
        intro i
        have hne0 : (Pi.single i (1 : ℝ) : Fin 5 → ℝ) ≠ 0 := hsingle_ne_zero i
        simp [w, hne0, hsingle_injective.eq_iff]
      refine (Finset.mem_convexHull').2 ?_
      refine ⟨w, ?_, ?_, ?_⟩
      · intro y hy
        rw [mem_zeroUnitVertices_iff] at hy
        rcases hy with rfl | ⟨i, rfl⟩
        · rw [hw_zero]
          linarith [hx.2]
        · rw [hw_single]
          exact hx.1 i
      · rw [zeroUnitVertices]
        rw [Finset.sum_insert]
        · rw [hw_zero]
          have himage :
              ∑ y ∈ Finset.univ.image (fun i : Fin 5 ↦ Pi.single i (1 : ℝ)), w y =
                ∑ i : Fin 5, x i := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl ?_
              intro i hi
              exact hw_single i
            · intro i _ j _ hij
              exact hsingle_injective hij
          rw [himage]
          linarith
        · intro hy
          rcases Finset.mem_image.mp hy with ⟨i, -, hi⟩
          exact hsingle_ne_zero i hi
      · rw [zeroUnitVertices]
        rw [Finset.sum_insert]
        · simp only [hw_zero, smul_zero, zero_add]
          calc
            ∑ y ∈ Finset.univ.image (fun i : Fin 5 ↦ Pi.single i (1 : ℝ)), w y • y
                = ∑ i : Fin 5, x i • Pi.single i (1 : ℝ) := by
                    rw [Finset.sum_image]
                    · refine Finset.sum_congr rfl ?_
                      intro i hi
                      rw [hw_single]
                    · intro i _ j _ hij
                      exact hsingle_injective hij
            _ = x := by
                  ext i
                  simp [Pi.single_apply]
        · intro hy
          rcases Finset.mem_image.mp hy with ⟨i, -, hi⟩
          exact hsingle_ne_zero i hi

/-- The clique-relaxation simplex inequality implies all one-round
triangle inequalities. -/
lemma clique_relaxation_subset_triangleRelaxation :
    K(SimpleGraph.completeGraph (Fin 5)) ⊆ triangleRelaxation := by
  intro x hx
  rw [mem_clique_relaxation_iff] at hx
  rw [mem_triangleRelaxation_iff]
  refine ⟨hx.1, ?_⟩
  intro i j k hij hik hjk
  -- The sum over any three distinct coordinates is bounded by the full nonnegative sum.
  have hsum_le :
      ({i, j, k} : Finset (Fin 5)).sum x ≤ ∑ l : Fin 5, x l := by
    exact Finset.sum_le_univ_sum_of_nonneg fun l ↦ hx.1 l
  have hsum_eq :
      ({i, j, k} : Finset (Fin 5)).sum x = x i + x j + x k := by
    simp [hij, hik, hjk, add_comm, add_left_comm]
  rw [hsum_eq] at hsum_le
  exact hsum_le.trans hx.2

end CompleteGraphPacking
