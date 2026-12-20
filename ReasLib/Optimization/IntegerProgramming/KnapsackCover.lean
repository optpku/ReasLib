/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Pi
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.IntegerProgramming.ZeroOneKnapsackPolytope
import Mathlib.Data.Finset.CastCard
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cover inequalities for binary knapsacks

A set `C` of items whose total weight exceeds capacity gives the valid inequality
`∑ j ∈ C, x j ≤ |C| - 1` for the binary knapsack polytope. The associated
linear functional has coefficient one on `C` and zero elsewhere. If `C` is
minimal, selecting all its items except any one gives a feasible point that is
tight for the inequality. The module also relates deletion of items to cover
minimality and embeds indicators of feasible supports into the polytope.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 7.1 and 7.7.
-/

@[expose] public section

open scoped BigOperators Matrix

variable {n : ℕ}

/-- The coefficient vector of the cover inequality attached to `C`. -/
def cover_indicator (C : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ if j ∈ C then 1 else 0

/-- The coefficient vector `cover_indicator C` has value `1` on `C` and `0` off `C`. -/
theorem cover_indicator_apply
    (C : Finset (Fin n)) (j : Fin n) :
    cover_indicator C j = if j ∈ C then 1 else 0 :=
  rfl

/-- Dotting `cover_indicator C` with `x` recovers the coordinate sum
over `C`. -/
theorem coverIndicator_dot_eq_sum
    (C : Finset (Fin n)) (x : Fin n → ℝ) :
    cover_indicator C ⬝ᵥ x = C.sum x := by
  -- Expand the indicator dot product into the cover sum.
  simp [dotProduct, cover_indicator]

/-- Every cover has at least two indices when each singleton item is
feasible. -/
theorem cover_card_ge_two
    (weights : Fin n → ℕ) (capacity : ℕ)
    (hweights_le_capacity : ∀ j, weights j ≤ capacity)
    (C : Finset (Fin n))
    (hC_cover : IsKnapsackCover weights capacity C) :
    2 ≤ C.card := by
  -- First rule out the empty cover.
  have hC_nonempty : C.Nonempty := by
    by_contra hC_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
    have hcover_lt : capacity < C.sum weights :=
      (isKnapsackCover_iff weights capacity C).1 hC_cover
    rw [hC_empty, Finset.sum_empty] at hcover_lt
    exact Nat.not_lt_zero capacity hcover_lt
  by_cases htwo : 2 ≤ C.card
  · exact htwo
  -- Otherwise the nonempty cover must be a singleton, which contradicts singleton feasibility.
  have hcard_one : C.card = 1 := by
    have hpos : 0 < C.card := Finset.card_pos.mpr hC_nonempty
    omega
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard_one
  have hcover_lt : capacity < ({j} : Finset (Fin n)).sum weights :=
    (isKnapsackCover_iff weights capacity {j}).1 hC_cover
  rw [Finset.sum_singleton] at hcover_lt
  exact False.elim <| (not_lt_of_ge (hweights_le_capacity j)) hcover_lt

/-- The omit-one point attached to `j ∈ C` has value `1` on
`C.erase j` and `0` elsewhere. -/
def omitPoint
    (C : Finset (Fin n)) (j : Fin n) : Fin n → ℝ :=
  fun i ↦ if i ∈ C.erase j then 1 else 0

/-- The omit-one point is supported on the cover. -/
theorem omitPoint_mem_zeroOutside
    (C : Finset (Fin n)) (j : Fin n) :
    omitPoint C j ∈ zero_outside C := by
  -- Coordinates outside `C` are automatically zero because `C.erase j ⊆ C`.
  intro i hiC
  simp [omitPoint, hiC]

/-- The weighted sum of the omit-one point is the erased cover-weight
sum. -/
theorem omitPoint_weightedSum_eq_eraseWeightSum
    (weights : Fin n → ℕ) (C : Finset (Fin n))
    {j : Fin n} (_hj : j ∈ C) :
    ∑ i, (weights i : ℝ) * omitPoint C j i = (((C.erase j).sum weights : ℕ) : ℝ) := by
  -- Rewrite the indicator-style sum as the erased finite sum.
  calc
    ∑ i, (weights i : ℝ) * omitPoint C j i =
        (fun i ↦ (weights i : ℝ)) ⬝ᵥ omitPoint C j := by
      rfl
    _ = omitPoint C j ⬝ᵥ (fun i ↦ (weights i : ℝ)) := by
      rw [dotProduct_comm]
    _ = cover_indicator (C.erase j) ⬝ᵥ (fun i ↦ (weights i : ℝ)) := by
      rfl
    _ = (((C.erase j).sum weights : ℕ) : ℝ) := by
      simpa using coverIndicator_dot_eq_sum (C.erase j) (fun i ↦ (weights i : ℝ))

/-- Summing the omit-one point over `C` gives the erased cardinality.
-/
private theorem omitPoint_coverSum_eq_cardErase
    (C : Finset (Fin n)) {j : Fin n} (_hj : j ∈ C) :
    C.sum (omitPoint C j) = ((C.erase j).card : ℝ) := by
  -- The omit-one point contributes `1` exactly on `C.erase j`.
  have hsplit : (C.erase j).sum (omitPoint C j) = C.sum (omitPoint C j) := by
    have hj_zero : omitPoint C j j = 0 := by
      simp only [omitPoint, ite_eq_right (Finset.notMem_erase j C)]
    simpa only [hj_zero, add_zero] using (C.sum_erase_add (omitPoint C j) _hj)
  calc
    C.sum (omitPoint C j) = (C.erase j).sum (omitPoint C j) := hsplit.symm
    _ = (C.erase j).sum (fun _ ↦ (1 : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [omitPoint, hi]
    _ = ((C.erase j).card : ℝ) := by
      simp

/-- The omit-one point is a feasible `0/1` knapsack point under
minimality. -/
theorem omitPoint_mem_zeroOneKnapsackSet
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    (hC_min : IsMinimalKnapsackCover weights capacity C)
    {j : Fin n} (hj : j ∈ C) :
    omitPoint C j ∈
      zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · -- Every coordinate of the omit-one point is either `0` or `1`.
    intro i
    by_cases hi : i ∈ C.erase j
    · right
      simp [omitPoint, hi]
    · left
      simp [omitPoint, hi]
  · -- The erased cover stays feasible by minimality.
    rw [omitPoint_weightedSum_eq_eraseWeightSum weights C hj]
    exact_mod_cast hC_min.erase_sum_le j hj

/-- Summing the omit-one point over `C` gives the cover right-hand
side. -/
theorem omitPoint_coverSum_eq_rhs
    (C : Finset (Fin n)) {j : Fin n} (hj : j ∈ C) :
    C.sum (omitPoint C j) = cover_inequality_rhs C := by
  -- Rewrite the cover sum to the erased cardinality normal form.
  rw [omitPoint_coverSum_eq_cardErase C hj, cover_inequality_rhs_eq]
  simpa using (Finset.cast_card_erase_of_mem (R := ℝ) hj)

/-- Dotting any coefficient vector with an omit-one point keeps only
the coefficients on `C.erase j`. -/
theorem omitPoint_dot_eq_sum_erase
    (d : Fin n → ℝ) (C : Finset (Fin n)) (j : Fin n) :
    d ⬝ᵥ omitPoint C j = (C.erase j).sum d := by
  -- Commute the dot product and identify the omit-one point with the erased-cover indicator.
  calc
    d ⬝ᵥ omitPoint C j = omitPoint C j ⬝ᵥ d := by
      rw [dotProduct_comm]
    _ = cover_indicator (C.erase j) ⬝ᵥ d := by
      rfl
    _ = (C.erase j).sum d := coverIndicator_dot_eq_sum (C.erase j) d

/-- Affine halfspaces given by linear inequalities are convex. -/
private theorem linearInequalitySublevel_convex
    (c : Fin n → ℝ) (δ : ℝ) :
    Convex ℝ {x : Fin n → ℝ | c ⬝ᵥ x ≤ δ} := by
  simpa [dotProductBilin_apply_apply] using
    convex_halfSpace_le (dotProductBilin ℝ ℝ c).isLinear δ

/-- Every binary feasible generator satisfies the cover inequality of
any cover `D`. -/
theorem binaryKnapsackGenerator_coverInequality
    (weights : Fin n → ℕ) (capacity : ℕ) (D : Finset (Fin n))
    {x : Fin n → ℝ}
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
    (hD_cover : IsKnapsackCover weights capacity D) :
    cover_indicator D ⬝ᵥ x ≤ cover_inequality_rhs D := by
  rw [mem_zero_one_knapsack_set_iff] at hx
  rcases hx with ⟨hbin, hcapacity⟩
  rw [coverIndicator_dot_eq_sum, cover_inequality_rhs_eq]
  by_contra hviol
  have hx_one : ∀ j ∈ D, x j = 1 := by
    intro j hj
    obtain hxj | hxj := hbin j
    · have hsum_erase : (D.erase j).sum x + x j = D.sum x := by
        simpa using D.sum_erase_add x hj
      have herase_le : (D.erase j).sum x ≤ ((D.erase j).card : ℝ) := by
        calc
          (D.erase j).sum x ≤ (D.erase j).sum (fun _ ↦ (1 : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            obtain hxi | hxi := hbin i
            · simp [hxi]
            · simp [hxi]
          _ = ((D.erase j).card : ℝ) := by
            simp
      have hcard_erase : ((D.erase j).card : ℝ) = (D.card : ℝ) - 1 := by
        simpa using (Finset.cast_card_erase_of_mem (R := ℝ) hj)
      linarith
    · exact hxj
  have hsum_weights :
      (((D.sum weights : ℕ) : ℝ)) = D.sum (fun i ↦ (weights i : ℝ) * x i) := by
    -- On `D`, the violation forces every binary coordinate to equal `1`.
    calc
      (((D.sum weights : ℕ) : ℝ)) = D.sum (fun i ↦ (weights i : ℝ)) := by
        simp
      _ = D.sum (fun i ↦ (weights i : ℝ) * x i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hx_one i hi, mul_one]
  have hterm_nonneg : ∀ i, 0 ≤ (weights i : ℝ) * x i := by
    intro i
    obtain hxi | hxi := hbin i
    · simp [hxi]
    · exact mul_nonneg (by exact_mod_cast Nat.zero_le (weights i)) (by simp [hxi])
  have hsubset_sum :
      D.sum (fun i ↦ (weights i : ℝ) * x i) ≤
        Finset.univ.sum (fun i ↦ (weights i : ℝ) * x i) := by
    exact Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hterm_nonneg i)
  have hcover_lt : (capacity : ℝ) < (((D.sum weights : ℕ) : ℝ)) := by
    exact_mod_cast (isKnapsackCover_iff weights capacity D).1 hD_cover
  linarith

/-- Every cover inequality is valid on the full `0,1` knapsack
polytope. -/
theorem coverInequality_validOnKnapsackPolytope
    (weights : Fin n → ℕ) (capacity : ℕ) (D : Finset (Fin n))
    (hD_cover : IsKnapsackCover weights capacity D) :
    is_valid_inequality
      (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
      (cover_indicator D)
      (cover_inequality_rhs D) := by
  apply is_valid_inequality_iff.mpr
  rw [zero_one_knapsack_polytope_eq_convexHull]
  intro x hx
  -- It is enough to verify the inequality on binary generators of the convex hull.
  have hsubset :
      convexHull ℝ (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)) ⊆
        {y : Fin n → ℝ | cover_indicator D ⬝ᵥ y ≤ cover_inequality_rhs D} := by
    refine convexHull_min ?_ (linearInequalitySublevel_convex (cover_indicator D)
      (cover_inequality_rhs D))
    intro y hy
    exact binaryKnapsackGenerator_coverInequality weights capacity D hy hD_cover
  exact hsubset hx

/-- A nonminimal cover contains an index whose deletion is still a
cover. -/
theorem exists_erase_cover_of_not_minimal
    (weights : Fin n → ℕ) (capacity : ℕ) (C : Finset (Fin n))
    (hC_cover : IsKnapsackCover weights capacity C)
    (hnot_min : ¬ IsMinimalKnapsackCover weights capacity C) :
    ∃ i ∈ C, IsKnapsackCover weights capacity (C.erase i) := by
  by_contra hno
  have h_all_feasible : ∀ i ∈ C, (C.erase i).sum weights ≤ capacity := by
    intro i hi
    by_contra hgt
    have hcover_erase : IsKnapsackCover weights capacity (C.erase i) := by
      exact (isKnapsackCover_iff weights capacity (C.erase i)).2 (lt_of_not_ge hgt)
    exact hno ⟨i, hi, hcover_erase⟩
  -- Reassembling the cover and all erase-feasibility inequalities gives minimality.
  exact hnot_min <| (isMinimalKnapsackCover_iff weights capacity C).2 ⟨hC_cover, h_all_feasible⟩

/-- The indicator of a support lies in the binary knapsack polytope if its total
weight is at most the capacity. -/
theorem ZeroOneKnapsack.coverIndicator_mem_polytope_of_sum_le
    (a : Fin n → ℕ)
    (b : ℕ)
    (D : Finset (Fin n))
    (hDsum : D.sum a ≤ b) :
    cover_indicator D ∈ zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ) := by
  rw [zero_one_knapsack_polytope_eq_convexHull]
  refine subset_convexHull ℝ _ ?_
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · -- The indicator of a finite set is binary on every coordinate.
    intro i
    by_cases hi : i ∈ D
    · right
      simp [cover_indicator, hi]
    · left
      simp [cover_indicator, hi]
  · -- The weight of the indicator vector is exactly the support sum.
    calc
      ∑ i, (a i : ℝ) * cover_indicator D i
          = ∑ i, cover_indicator D i * (a i : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [mul_comm]
      _ = cover_indicator D ⬝ᵥ (fun i ↦ (a i : ℝ)) := by
            rfl
      _ = D.sum (fun i ↦ (a i : ℝ)) := by
            simpa using coverIndicator_dot_eq_sum D (fun i ↦ (a i : ℝ))
      _ = ((D.sum a : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
      _ ≤ (b : ℝ) := by
            exact_mod_cast hDsum
