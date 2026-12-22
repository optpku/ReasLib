/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace.Facet
public import ReasLib.Optimization.IntegerProgramming.KnapsackCover
import Mathlib.Data.Finset.CastCard
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Facets from minimal knapsack covers

Fix the coordinates outside a cover `C` to zero in the binary knapsack polytope.
If every item fits individually, the inequality that selects at most
`|C| - 1` items from `C` defines a facet of this restricted polytope exactly
when `C` is minimal. For a minimal cover, selecting all but one of its items
gives feasible points on the equality face.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.1.
-/

@[expose] public section

open scoped BigOperators Matrix

variable {n : ℕ}

/-- The restricted polytope `P_C = conv(K) ∩ {x : ℝ^n | x_j = 0 for j ∉ C}` associated with a
cover `C`. -/
def cover_restricted_polytope
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n)) : Set (Fin n → ℝ) :=
  zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩ zero_outside C

/-- Membership in `cover_restricted_polytope weights capacity C` means belonging to the knapsack
polytope and vanishing outside `C`. -/
theorem mem_cover_restricted_polytope_iff
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ cover_restricted_polytope weights capacity C ↔
      x ∈ zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∧
        x ∈ zero_outside C :=
  Iff.rfl

/-- For a minimal cover `C` and `j ∈ C`, the omit-one point lies in the restricted polytope `P_C`. -/
theorem omitPoint_mem_coverRestrictedPolytope
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    (hC_min : IsMinimalKnapsackCover weights capacity C)
    {j : Fin n} (hj : j ∈ C) :
    omitPoint C j ∈ cover_restricted_polytope weights capacity C := by
  rw [mem_cover_restricted_polytope_iff]
  constructor
  · -- A feasible generator of the knapsack set lies in its convex hull.
    rw [zero_one_knapsack_polytope_eq_convexHull]
    exact subset_convexHull ℝ (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
      (omitPoint_mem_zeroOneKnapsackSet weights capacity C hC_min hj)
  · -- The omit-one point already vanishes off the cover.
    exact omitPoint_mem_zeroOutside C j

/-- Every subcover inequality remains valid on the restricted
polytope `P_C`. -/
private theorem subcoverInequality_validOnRestrictedPolytope
    (weights : Fin n → ℕ) (capacity : ℕ)
    (C D : Finset (Fin n))
    (_hD_subset : D ⊆ C)
    (hD_cover : IsKnapsackCover weights capacity D) :
    is_valid_inequality
      (cover_restricted_polytope weights capacity C)
      (Finset.indicatorVector D)
      (cover_inequality_rhs D) := by
  apply is_valid_inequality_iff.mpr
  intro x hx
  -- Restriction only shrinks the ambient set, so full-polytope validity suffices.
  exact is_valid_inequality_iff.mp
    (coverInequality_validOnKnapsackPolytope weights capacity D hD_cover) hx.1

/-- The coordinate upper bound `x i ≤ 1` is valid on the restricted
polytope `P_C`. -/
theorem coordinateUpper_validOnRestrictedPolytope
    (weights : Fin n → ℕ) (capacity : ℕ)
    (C : Finset (Fin n)) (i : Fin n) :
    is_valid_inequality
      (cover_restricted_polytope weights capacity C)
      (Pi.single i (1 : ℝ))
      1 := by
  have hfull :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
        (Pi.single i (1 : ℝ))
        1 := by
    apply is_valid_inequality_iff.mpr
    rw [zero_one_knapsack_polytope_eq_convexHull]
    intro x hx
    have hsubset :
        convexHull ℝ (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ)) ⊆
          {y : Fin n → ℝ | Pi.single i (1 : ℝ) ⬝ᵥ y ≤ 1} := by
      have hconvex : Convex ℝ {y : Fin n → ℝ | Pi.single i (1 : ℝ) ⬝ᵥ y ≤ 1} := by
        simpa [dotProductBilin_apply_apply] using
          convex_halfSpace_le (dotProductBilin ℝ ℝ (Pi.single i (1 : ℝ))).isLinear 1
      refine convexHull_min ?_ hconvex
      intro y hy
      rw [mem_zero_one_knapsack_set_iff] at hy
      rcases hy with ⟨hbin, _⟩
      obtain hyi | hyi := hbin i
      · simp [hyi]
      · simp [hyi]
    exact hsubset hx
  apply is_valid_inequality_iff.mpr
  intro x hx
  exact is_valid_inequality_iff.mp hfull hx.1

/-- For a minimal cover `C` and `j ∈ C`, the omit-one point lies in the cover equality face. -/
theorem coverErasePoint_memFace
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    (hC_min : IsMinimalKnapsackCover weights capacity C)
    {j : Fin n} (hj : j ∈ C) :
    omitPoint C j ∈
      face_set
        (cover_restricted_polytope weights capacity C)
        (Finset.indicatorVector C)
        (cover_inequality_rhs C) := by
  -- The omit-one point is feasible and attains the cover inequality at equality.
  refine (mem_face_set_iff).2 ?_
  exact ⟨omitPoint_mem_coverRestrictedPolytope weights capacity C hC_min hj,
    by simpa [Finset.indicatorVector_dotProduct] using omitPoint_coverSum_eq_rhs C hj⟩

/-- On the restricted polytope, a normal vector that is constant on
`C` evaluates as that constant times the cover sum. -/
private theorem dotProduct_eq_constant_mul_coverSum_onRestrictedPolytope
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    {d x : Fin n → ℝ} {t : ℝ}
    (hx : x ∈ cover_restricted_polytope weights capacity C)
    (hconst : ∀ j ∈ C, d j = t) :
    d ⬝ᵥ x = t * C.sum x := by
  have hx_zero : ∀ j, j ∉ C → x j = 0 := (mem_zero_outside_iff C x).1 hx.2
  have hx_eq : x = fun j ↦ if j ∈ C then x j else 0 := by
    ext j
    by_cases hj : j ∈ C
    · simp [hj]
    · simp [hj, hx_zero j hj]
  -- Rewrite every nonzero coefficient on the support to the common constant `t`.
  calc
    d ⬝ᵥ x = d ⬝ᵥ (fun j ↦ if j ∈ C then x j else 0) := by
      exact congrArg (fun y ↦ d ⬝ᵥ y) hx_eq
    _ = C.sum (fun j ↦ d j * x j) := by
      simp [dotProduct]
    _ = C.sum (fun j ↦ t * x j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hconst j hj]
    _ = t * C.sum x := by
      rw [Finset.mul_sum]

/-- If every singleton item is feasible and `i ∈ C`, the unit vector `e_i` belongs to the
restricted polytope `P_C`. -/
theorem singleOne_mem_coverRestrictedPolytope
    (weights : Fin n → ℕ) (capacity : ℕ)
    (hweights_le_capacity : ∀ j, weights j ≤ capacity)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∈ C) :
    Pi.single i (1 : ℝ) ∈ cover_restricted_polytope weights capacity C := by
  rw [mem_cover_restricted_polytope_iff]
  constructor
  · -- Feasibility follows because item `i` is not overweight on its own.
    have hi_not_over :
        i ∉ zero_one_knapsack_overweight_indices (fun j ↦ (weights j : ℝ)) (capacity : ℝ) := by
      simpa [zero_one_knapsack_overweight_indices] using
        not_lt_of_ge (show (weights i : ℝ) ≤ (capacity : ℝ) by
          exact_mod_cast hweights_le_capacity i)
    exact single_one_mem_zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) i hi_not_over
  · -- The unit vector is supported on `C` because `i ∈ C`.
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact False.elim (hj hi)
    · simp [hji]

/-- If an equality section of the restricted polytope contains the equality face of a
minimal cover, its normal is constant on the cover coordinates, and its right-hand side
is that constant times the cover right-hand side. -/
theorem containingFace_constantOnCover
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    (hC_min : IsMinimalKnapsackCover weights capacity C)
    {d : Fin n → ℝ} {ε : ℝ}
    (hcontain :
      face_set
          (cover_restricted_polytope weights capacity C)
          (Finset.indicatorVector C)
          (cover_inequality_rhs C) ⊆
        face_set
          (cover_restricted_polytope weights capacity C)
          d
          ε) :
    ∃ t, (∀ j ∈ C, d j = t) ∧ ε = t * cover_inequality_rhs C := by
  have hC_nonempty : C.Nonempty := by
    by_contra hC_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
    have hcover_lt : capacity < C.sum weights := hC_min.sum_gt_capacity
    rw [hC_empty, Finset.sum_empty] at hcover_lt
    exact Nat.not_lt_zero capacity hcover_lt
  obtain ⟨j0, hj0⟩ := hC_nonempty
  have hsumErase_eq : ∀ j, j ∈ C → (C.erase j).sum d = ε := by
    intro j hj
    have hjFace :
        omitPoint C j ∈
          face_set
            (cover_restricted_polytope weights capacity C)
            (Finset.indicatorVector C)
            (cover_inequality_rhs C) :=
      coverErasePoint_memFace weights capacity C hC_min hj
    have hjContain :
        omitPoint C j ∈
          face_set
            (cover_restricted_polytope weights capacity C)
            d
            ε :=
      hcontain hjFace
    -- Every omit-one witness satisfies the containing-face equation.
    simpa [omitPoint_dot_eq_sum_erase] using (mem_face_set_iff.mp hjContain).2
  let t := d j0
  have hconst : ∀ j ∈ C, d j = t := by
    intro j hj
    have hsumj : (C.erase j).sum d + d j = C.sum d := by
      simpa using C.sum_erase_add d hj
    have hsumj0 : (C.erase j0).sum d + d j0 = C.sum d := by
      simpa using C.sum_erase_add d hj0
    -- Comparing the equal erased sums forces every active coefficient to equal the anchor one.
    dsimp [t]
    linarith [hsumErase_eq j hj, hsumErase_eq j0 hj0, hsumj, hsumj0]
  refine ⟨t, hconst, ?_⟩
  have hj0P :
      omitPoint C j0 ∈ cover_restricted_polytope weights capacity C :=
    omitPoint_mem_coverRestrictedPolytope weights capacity C hC_min hj0
  have hj0Contain :
      omitPoint C j0 ∈
        face_set
          (cover_restricted_polytope weights capacity C)
          d
          ε :=
    hcontain (coverErasePoint_memFace weights capacity C hC_min hj0)
  -- Evaluating the containing face on one omit-one witness recovers the exposed right-hand side.
  calc
    ε = d ⬝ᵥ omitPoint C j0 := (mem_face_set_iff.mp hj0Contain).2.symm
    _ = t * C.sum (omitPoint C j0) :=
      dotProduct_eq_constant_mul_coverSum_onRestrictedPolytope
        weights capacity C hj0P hconst
    _ = t * cover_inequality_rhs C := by
      rw [omitPoint_coverSum_eq_rhs C hj0]

/-- Once a containing face has constant coefficients on `C`, its
equality set is already contained in the cover face. -/
private theorem containingFace_subset_coverFace_of_constantOnCover
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    {d : Fin n → ℝ} {ε t : ℝ}
    (hconst : ∀ j ∈ C, d j = t)
    (hε : ε = t * cover_inequality_rhs C)
    (ht : 0 < t) :
    face_set
        (cover_restricted_polytope weights capacity C)
        d
        ε ⊆
      face_set
        (cover_restricted_polytope weights capacity C)
        (Finset.indicatorVector C)
        (cover_inequality_rhs C) := by
  intro x hx
  rcases (mem_face_set_iff.mp hx) with ⟨hxP, hxEq⟩
  have hxEq' : d ⬝ᵥ x = t * cover_inequality_rhs C := by
    simpa [hε] using hxEq
  have hdot :
      d ⬝ᵥ x = t * C.sum x :=
    dotProduct_eq_constant_mul_coverSum_onRestrictedPolytope weights capacity C hxP hconst
  have hsum_eq : C.sum x = cover_inequality_rhs C := by
    -- The positive scalar `t` lets us transport the exposed-face equation back to the cover sum.
    have hmul : t * C.sum x = t * cover_inequality_rhs C := by
      calc
        t * C.sum x = d ⬝ᵥ x := by simpa using hdot.symm
        _ = t * cover_inequality_rhs C := hxEq'
    nlinarith [hmul, ht]
  exact (mem_face_set_iff).2 ⟨hxP, by simpa [Finset.indicatorVector_dotProduct] using hsum_eq⟩

/-- If deleting `i` still leaves a cover, then every point on the
cover face has `i`th coordinate equal to `1`. -/
theorem coverFace_coordinate_eq_one_of_eraseCover
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∈ C)
    (hEraseCover : IsKnapsackCover weights capacity (C.erase i))
    {x : Fin n → ℝ}
    (hx :
      x ∈
        face_set
          (cover_restricted_polytope weights capacity C)
          (Finset.indicatorVector C)
          (cover_inequality_rhs C)) :
    x i = 1 := by
  rcases (mem_face_set_iff.mp hx) with ⟨hxP, hxEq⟩
  have hsubvalid :=
    subcoverInequality_validOnRestrictedPolytope
      weights capacity C (C.erase i) (Finset.erase_subset i C) hEraseCover
  have hsub :
      (C.erase i).sum x ≤ cover_inequality_rhs (C.erase i) := by
    simpa [Finset.indicatorVector_dotProduct] using is_valid_inequality_iff.mp hsubvalid hxP
  have hcoord :
      x i ≤ 1 := by
    have hcoordValid := coordinateUpper_validOnRestrictedPolytope weights capacity C i
    simpa [dotProduct, Pi.single_apply] using is_valid_inequality_iff.mp hcoordValid hxP
  have hsum :
      (C.erase i).sum x + x i = cover_inequality_rhs C := by
    calc
      (C.erase i).sum x + x i = C.sum x := by
        simpa using C.sum_erase_add x hi
      _ = cover_inequality_rhs C := by
        simpa [Finset.indicatorVector_dotProduct] using hxEq
  have hcard :
      (((C.erase i).card : ℝ)) = (C.card : ℝ) - 1 := by
    simpa using (Finset.cast_card_erase_of_mem (R := ℝ) hi)
  -- The erase-cover inequality plus the unit-box bound force the deleted coordinate to be `1`.
  rw [cover_inequality_rhs_eq, hcard] at hsub
  rw [cover_inequality_rhs_eq] at hsum
  linarith

/-- Let `K` be the `0,1` knapsack set with weights `weights` and capacity
`capacity`, and let `C` be a cover for `K`. Assuming each single item is itself feasible,
that is, `weights j ≤ capacity` for all `j`, the cover inequality associated with `C` is
facet-defining for
`P_C = conv(K) ∩ {x : ℝ^n | x_j = 0 for j ∉ C}` if and only if `C` is a minimal cover. -/
theorem cover_inequality_facet_defining_iff_minimal_cover
    (weights : Fin n → ℕ) (capacity : ℕ)
    (hweights_le_capacity : ∀ j, weights j ≤ capacity)
    (C : Finset (Fin n))
    (hC_cover : IsKnapsackCover weights capacity C) :
    facet_defining_inequality
      (cover_restricted_polytope weights capacity C)
      (Finset.indicatorVector C)
      (cover_inequality_rhs C) ↔
      IsMinimalKnapsackCover weights capacity C := by
  let P := cover_restricted_polytope weights capacity C
  let F := face_set P (Finset.indicatorVector C) (cover_inequality_rhs C)
  have hzeroPoly :
      (0 : Fin n → ℝ) ∈
        zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
    simpa using zero_mem_zero_one_knapsack_polytope
      (fun i ↦ (weights i : ℝ))
      (show (0 : ℝ) ≤ (capacity : ℝ) by exact_mod_cast Nat.zero_le capacity)
  have hzeroSupport : (0 : Fin n → ℝ) ∈ zero_outside C := by
    intro j hj
    simp
  have hzeroP : (0 : Fin n → ℝ) ∈ P := by
    simpa [P, mem_cover_restricted_polytope_iff] using And.intro hzeroPoly hzeroSupport
  constructor
  · intro hfacet
    have hfacetFace : is_facet P F := by
      simpa [P, F] using (facet_defining_inequality_iff.mp hfacet).2
    by_contra hnot_min
    obtain ⟨i, hi, hEraseCover⟩ :=
      exists_erase_cover_of_not_minimal weights capacity C hC_cover hnot_min
    have hsubset_coord :
        F ⊆ face_set P (Pi.single i (1 : ℝ)) 1 := by
      intro x hxF
      have hxi_one :
          x i = 1 :=
        coverFace_coordinate_eq_one_of_eraseCover
          weights capacity C hi hEraseCover (by simpa [P, F] using hxF)
      -- The erase-cover bridge turns the cover face into a coordinate-one face.
      exact (mem_face_set_iff).2
        ⟨(mem_face_set_iff.mp hxF).1, by simp [hxi_one]⟩
    have hcoordProper : is_proper_face P (face_set P (Pi.single i (1 : ℝ)) 1) := by
      rw [is_proper_face_iff]
      refine ⟨?_, ?_, ?_⟩
      · simpa [P] using
          isExposed_face_set_of_valid_inequality
            (coordinateUpper_validOnRestrictedPolytope weights capacity C i)
      · have hsingleP : Pi.single i (1 : ℝ) ∈ P := by
          simpa [P] using
            singleOne_mem_coverRestrictedPolytope
              weights capacity hweights_le_capacity C hi
        exact ⟨Pi.single i 1,
          (mem_face_set_iff).2 ⟨hsingleP, by simp⟩⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          exact (mem_face_set_iff.mp hx).1
        · intro hPsup
          have hzeroFace : (0 : Fin n → ℝ) ∈ face_set P (Pi.single i (1 : ℝ)) 1 :=
            hPsup hzeroP
          have hzeroEq : Pi.single i (1 : ℝ) ⬝ᵥ (0 : Fin n → ℝ) = 1 :=
            (mem_face_set_iff.mp hzeroFace).2
          simp [dotProduct, Pi.single_apply] at hzeroEq
    have hcoordEq :
        face_set P (Pi.single i (1 : ℝ)) 1 = F :=
      is_facet_maximal hfacetFace hcoordProper hsubset_coord
    have hsingleFace : Pi.single i (1 : ℝ) ∈ face_set P (Pi.single i (1 : ℝ)) 1 := by
      refine (mem_face_set_iff).2 ?_
      refine ⟨?_, by simp [dotProduct, Pi.single_apply]⟩
      simpa [P] using
        singleOne_mem_coverRestrictedPolytope weights capacity hweights_le_capacity C hi
    have hsingleNotF : Pi.single i (1 : ℝ) ∉ F := by
      intro hsingleF
      have hEraseCard_ge_two :
          2 ≤ (C.erase i).card :=
        cover_card_ge_two weights capacity hweights_le_capacity (C.erase i) hEraseCover
      have hEraseCard_ge_two_real :
          (2 : ℝ) ≤ ((C.erase i).card : ℝ) := by
        exact_mod_cast hEraseCard_ge_two
      have hcard :
          (((C.erase i).card : ℝ)) = (C.card : ℝ) - 1 := by
        simpa using (Finset.cast_card_erase_of_mem (R := ℝ) hi)
      have hEq :
          Finset.indicatorVector C ⬝ᵥ Pi.single i (1 : ℝ) = cover_inequality_rhs C :=
        (mem_face_set_iff.mp hsingleF).2
      rw [cover_inequality_rhs_eq, ← hcard] at hEq
      have hEq' : (1 : ℝ) = ((C.erase i).card : ℝ) := by
        simpa [Finset.indicatorVector, dotProduct, Pi.single_apply, hi] using hEq
      linarith
    exact hsingleNotF (by simpa [hcoordEq] using hsingleFace)
  · intro hC_min
    have hC_cover_min : IsKnapsackCover weights capacity C := hC_min.toIsKnapsackCover
    have hvalid :
        is_valid_inequality P (Finset.indicatorVector C) (cover_inequality_rhs C) := by
      simpa [P] using
        subcoverInequality_validOnRestrictedPolytope
          weights capacity C C (by intro j hj; exact hj) hC_cover_min
    have hC_card_ge_two :
        2 ≤ C.card :=
      cover_card_ge_two weights capacity hweights_le_capacity C hC_cover_min
    have hC_nonempty : C.Nonempty := by
      have hcard_pos : 0 < C.card := by
        omega
      exact Finset.card_pos.mp hcard_pos
    have hRhs_pos : 0 < cover_inequality_rhs C := by
      have hC_card_ge_two_real : (2 : ℝ) ≤ (C.card : ℝ) := by
        exact_mod_cast hC_card_ge_two
      rw [cover_inequality_rhs_eq]
      linarith
    have hproper : is_proper_face P F := by
      rw [is_proper_face_iff]
      refine ⟨?_, ?_, ?_⟩
      · simpa [P, F] using isExposed_face_set_of_valid_inequality hvalid
      · obtain ⟨j0, hj0⟩ := hC_nonempty
        exact ⟨omitPoint C j0, by
          simpa [P, F] using coverErasePoint_memFace weights capacity C hC_min hj0⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          exact (mem_face_set_iff.mp hx).1
        · intro hPsup
          have hzeroFace : (0 : Fin n → ℝ) ∈ F := hPsup hzeroP
          have hzeroEq :
              Finset.indicatorVector C ⬝ᵥ (0 : Fin n → ℝ) = cover_inequality_rhs C :=
            (mem_face_set_iff.mp hzeroFace).2
          have hzeroEq' : (0 : ℝ) = cover_inequality_rhs C := by
            simpa [Finset.indicatorVector_dotProduct] using hzeroEq
          exact (ne_of_gt hRhs_pos) hzeroEq'.symm
    refine (facet_defining_inequality_iff).2 ?_
    refine ⟨hvalid, (is_facet_iff).2 ?_⟩
    refine ⟨hproper, ?_⟩
    intro G hG hsubset
    rcases (is_proper_face_iff.mp hG) with ⟨hG_exposed, hG_nonempty, hG_ssubset⟩
    rcases hG_exposed.exists_eq_face_set_of_nonempty hG_nonempty with
      ⟨d, ε, hvalidG, hG_eq⟩
    have hsubset' :
        F ⊆ face_set P d ε := by
      simpa [F, hG_eq] using hsubset
    -- Route correction: normalize the exposing vector on `C` with omit-one witnesses, then
    -- transport that normalized equation back to the cover face.
    obtain ⟨t, hconst, hε⟩ :=
      containingFace_constantOnCover weights capacity C hC_min hsubset'
    have hε_nonneg : 0 ≤ ε := by
      have hzeroValid : d ⬝ᵥ (0 : Fin n → ℝ) ≤ ε := is_valid_inequality_iff.mp hvalidG hzeroP
      simpa using hzeroValid
    have ht_nonneg : 0 ≤ t := by
      by_contra ht_neg
      have hmul_neg : t * cover_inequality_rhs C < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge ht_neg) hRhs_pos
      rw [hε] at hε_nonneg
      linarith
    have ht_ne : t ≠ 0 := by
      intro ht_zero
      have hface_eq_P : face_set P d ε = P := by
        ext x
        rw [mem_face_set_iff]
        constructor
        · intro hx
          exact hx.1
        · intro hxP
          have hconst_zero : ∀ j ∈ C, d j = 0 := by
            intro j hj
            rw [hconst j hj, ht_zero]
          refine ⟨hxP, ?_⟩
          calc
            d ⬝ᵥ x = 0 * C.sum x := by
              simpa using
                dotProduct_eq_constant_mul_coverSum_onRestrictedPolytope
                  weights capacity C hxP hconst_zero
            _ = ε := by
              simp [hε, ht_zero]
      exact hG_ssubset.ne (hG_eq.trans hface_eq_P)
    have ht : 0 < t := by
      exact lt_of_le_of_ne ht_nonneg (by simpa using ht_ne.symm)
    have hsubset_back :
        face_set P d ε ⊆ F := by
      simpa [P, F] using
        containingFace_subset_coverFace_of_constantOnCover
          weights capacity C hconst hε ht
    have hface_eq : face_set P d ε = F :=
      Set.Subset.antisymm hsubset_back hsubset'
    simpa [F] using hG_eq.trans hface_eq
