/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import ReasLib.Optimization.IntegerProgramming.KnapsackCoverFacets
public import ReasLib.Optimization.IntegerProgramming.CoverLifting
public import ReasLib.Optimization.IntegerProgramming.LastCoordinateLifting
public import ReasLib.Optimization.IntegerProgramming.Lifting
public import Mathlib.LinearAlgebra.Matrix.Notation
import ReasLib.Optimization.IntegerProgramming.ZeroOne
import ReasLib.Optimization.Constraints.ExposedFace.Dimension
import ReasLib.LinearAlgebra.AffineIndependent
import Mathlib.Data.Finset.CastCard
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifted cover facets for a capacity-22 knapsack

For the binary knapsack with weights `(8, 7, 6, 4, 6, 6, 6)` and capacity `22`,
the first four items form a minimal cover. Its cover inequality has right-hand
side `3`. Sequential lifting gives three distinct facet inequalities, each
assigning coefficient one to a different item outside the cover. A further
facet assigns coefficient `1/2` to all three outside items. The module also
gives conditions on the lifting profile that make this fractional lifting the
unique pointwise maximal one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 7.2 and 7.7.
-/

open scoped BigOperators Matrix

public section

namespace Knapsack22

open ReasLib.Optimization.IntegerProgramming (exists_natCast_eq_of_binaryCoords)

/-- The natural-valued weight vector `(8,7,6,4,6,6,6)` of the capacity-22 knapsack. -/
@[expose] def weightsNat : Fin 7 → ℕ :=
  ![8, 7, 6, 4, 6, 6, 6]

/-- The real-valued weight vector obtained by casting each coordinate of `weightsNat`. -/
abbrev weights : Fin 7 → ℝ :=
  fun i ↦ (weightsNat i : ℝ)

/-- The first four items of the capacity-22 knapsack, with zero-based indices `{0,1,2,3}`. -/
@[expose] def cover : Finset (Fin 7) :=
  {0, 1, 2, 3}

/-- The lifted inequality `x₁ + x₂ + x₃ + x₄ + x₅ ≤ 3` obtained from the order `5,6,7`. -/
@[expose] def liftedCoeffs5 : Fin 7 → ℝ :=
  lifted_cover_inequality_coeff
    cover
    ![(0 : ℝ), 0, 0, 0, 1, 0, 0]

/-- The lifted inequality `x₁ + x₂ + x₃ + x₄ + x₆ ≤ 3` obtained from the symmetric order
`6,5,7`. -/
@[expose] def liftedCoeffs6 : Fin 7 → ℝ :=
  lifted_cover_inequality_coeff
    cover
    ![(0 : ℝ), 0, 0, 0, 0, 1, 0]

/-- The lifted inequality `x₁ + x₂ + x₃ + x₄ + x₇ ≤ 3` obtained from the symmetric order
`7,5,6`. -/
@[expose] def liftedCoeffs7 : Fin 7 → ℝ :=
  lifted_cover_inequality_coeff
    cover
    ![(0 : ℝ), 0, 0, 0, 0, 0, 1]

/-- The lifted coefficients with value one on the cover and one half on each of the three remaining items. -/
@[expose] noncomputable def fractionalLiftedCoeffs : Fin 7 → ℝ :=
  lifted_cover_inequality_coeff
    cover
    ![(0 : ℝ), 0, 0, 0, (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Every singleton item fits in the capacity-`22` knapsack. -/
lemma weight_le_capacity (j : Fin 7) :
    weightsNat j ≤ 22 := by
  -- The displayed instance has all weights at most the right-hand side `22`.
  fin_cases j <;> norm_num [weightsNat]

/-- The first lifting slice cannot contain three of the first four cover
variables simultaneously. -/
lemma slice5_nat_sum_le
    (x : Fin 5 → ℕ)
    (hx01 : ∀ i, x i ≤ 1)
    (hxlast : ((x (Fin.last 4) : ℕ) : ℝ) = 1)
    (hweight : ∑ i, (![8, 7, 6, 4, 6] : Fin 5 → ℝ) i * (x i : ℝ) ≤ 22) :
    ∑ i : Fin 4, x i.castSucc ≤ 2 := by
  have hx0 := hx01 0
  have hx1 := hx01 1
  have hx2 := hx01 2
  have hx3 := hx01 3
  have hx4 := hx01 4
  have hxlastNat : x (Fin.last 4) = 1 := by
    exact_mod_cast hxlast
  have hxlastReal : (x (Fin.last 4) : ℝ) = 1 := by
    exact_mod_cast hxlastNat
  have hweightReal := hweight
  norm_num [Fin.sum_univ_succ] at hweightReal
  have h3 : (Fin.succ 2 : Fin 5) = 3 := by decide
  have h4 : ((Fin.succ 2).succ : Fin 5) = 4 := by decide
  rw [h3, h4] at hweightReal
  have hxlastReal' : (x 4 : ℝ) = 1 := by
    simpa using hxlastReal
  -- Normalize the displayed slice to the residual-capacity inequality with `x₅ = 1`.
  have hresidualReal :
      (8 : ℝ) * x 0 + (7 : ℝ) * x 1 + (6 : ℝ) * x 2 + (4 : ℝ) * x 3 ≤ 16 := by
    nlinarith [hweightReal, hxlastReal']
  have hresidual :
      8 * x 0 + 7 * x 1 + 6 * x 2 + 4 * x 3 ≤ 16 := by
    exact_mod_cast hresidualReal
  have hsum : x 0 + x 1 + x 2 + x 3 ≤ 2 := by
    omega
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

/-- Once `x₆ = 1`, the remaining five binary coordinates have sum at most
`3`. -/
lemma slice6_nat_sum_le
    (x : Fin 6 → ℕ)
    (hx01 : ∀ i, x i ≤ 1)
    (hxlast : ((x (Fin.last 5) : ℕ) : ℝ) = 1)
    (hweight : ∑ i, (![8, 7, 6, 4, 6, 6] : Fin 6 → ℝ) i * (x i : ℝ) ≤ 22) :
    ∑ i : Fin 5, x i.castSucc ≤ 3 := by
  have hx0 := hx01 0
  have hx1 := hx01 1
  have hx2 := hx01 2
  have hx3 := hx01 3
  have hx4 := hx01 4
  have hx5 := hx01 5
  have hxlastNat : x (Fin.last 5) = 1 := by
    exact_mod_cast hxlast
  have hxlastReal : (x (Fin.last 5) : ℝ) = 1 := by
    exact_mod_cast hxlastNat
  have hweightReal := hweight
  norm_num [Fin.sum_univ_succ] at hweightReal
  have h3 : (Fin.succ 2 : Fin 6) = 3 := by decide
  have h4 : ((Fin.succ 2).succ : Fin 6) = 4 := by decide
  have h5 : ((Fin.succ 2).succ.succ : Fin 6) = 5 := by decide
  rw [h3, h4, h5] at hweightReal
  have hxlastReal' : (x 5 : ℝ) = 1 := by
    simpa using hxlastReal
  -- Fixing `x₆ = 1` leaves capacity `16` for the first five coordinates.
  have hresidualReal :
      (8 : ℝ) * x 0 + (7 : ℝ) * x 1 + (6 : ℝ) * x 2 + (4 : ℝ) * x 3 + (6 : ℝ) * x 4 ≤ 16 := by
    nlinarith [hweightReal, hxlastReal']
  have hresidual :
      8 * x 0 + 7 * x 1 + 6 * x 2 + 4 * x 3 + 6 * x 4 ≤ 16 := by
    exact_mod_cast hresidualReal
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 ≤ 3 := by
    omega
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

/-- Once `x₇ = 1`, the first six binary coordinates still have sum at
most `3`. -/
lemma slice7_nat_sum_le
    (x : Fin 7 → ℕ)
    (hx01 : ∀ i, x i ≤ 1)
    (hxlast : ((x (Fin.last 6) : ℕ) : ℝ) = 1)
    (hweight : ∑ i, (![8, 7, 6, 4, 6, 6, 6] : Fin 7 → ℝ) i * (x i : ℝ) ≤ 22) :
    ∑ i : Fin 6, x i.castSucc ≤ 3 := by
  have hx0 := hx01 0
  have hx1 := hx01 1
  have hx2 := hx01 2
  have hx3 := hx01 3
  have hx4 := hx01 4
  have hx5 := hx01 5
  have hx6 := hx01 6
  have hxlastNat : x (Fin.last 6) = 1 := by
    exact_mod_cast hxlast
  have hxlastReal : (x (Fin.last 6) : ℝ) = 1 := by
    exact_mod_cast hxlastNat
  have hweightReal := hweight
  norm_num [Fin.sum_univ_succ] at hweightReal
  have h3 : (Fin.succ 2 : Fin 7) = 3 := by decide
  have h4 : ((Fin.succ 2).succ : Fin 7) = 4 := by decide
  have h5 : ((Fin.succ 2).succ.succ : Fin 7) = 5 := by decide
  have h6 : ((Fin.succ 2).succ.succ.succ : Fin 7) = 6 := by decide
  rw [h3, h4, h5, h6] at hweightReal
  have hxlastReal' : (x 6 : ℝ) = 1 := by
    simpa using hxlastReal
  -- The last coordinate again consumes weight `6`, so the residual support has size at most `3`.
  have hresidualReal :
      (8 : ℝ) * x 0 + (7 : ℝ) * x 1 + (6 : ℝ) * x 2 + (4 : ℝ) * x 3 +
        (6 : ℝ) * x 4 + (6 : ℝ) * x 5 ≤ 16 := by
    nlinarith [hweightReal, hxlastReal']
  have hresidual :
      8 * x 0 + 7 * x 1 + 6 * x 2 + 4 * x 3 + 6 * x 4 + 6 * x 5 ≤ 16 := by
    exact_mod_cast hresidualReal
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 ≤ 3 := by
    omega
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

/-- The `x₅ = 1` slice objective reaches the maximal value `2`. -/
lemma slice5_isGreatest :
    IsGreatest
      (last_coordinate_slice_values
        (zero_one_knapsack_set (![8, 7, 6, 4, 6] : Fin 5 → ℝ) 22)
        (fun _ : Fin 4 ↦ (1 : ℝ))
        1)
      2 := by
  refine ⟨?_, ?_⟩
  · -- The binary witness `(1,1,0,0,1)` attains the value `2` on the `x₅ = 1` slice.
    refine mem_last_coordinate_slice_values_iff.mpr ?_
    have hlast : (Fin.last 4 : Fin 5) = 4 := by decide
    refine ⟨![1, 1, 0, 0, 1], ?_, ?_, ?_⟩
    · rw [mem_zero_one_knapsack_set_iff]
      constructor
      · intro i
        fin_cases i <;> simp
      · norm_num [Fin.sum_univ_succ]
    · simp [hlast]
    · norm_num [partial_lifting_value_eq_sum, Fin.sum_univ_succ]
  · intro t ht
    rcases mem_last_coordinate_slice_values_iff.mp ht with ⟨x, hxS, hxlast, rfl⟩
    rw [mem_zero_one_knapsack_set_iff] at hxS
    rcases hxS with ⟨hbin, hweight⟩
    rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
    have hupperNat :=
      slice5_nat_sum_le y hy01 (by simpa using hxlast) hweight
    have hupperReal : ∑ i : Fin 4, ((y i.castSucc : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hupperNat
    -- After converting to natural `0/1` coordinates, the upper bound is exactly the slice bound.
    simpa [partial_lifting_value_eq_sum]
      using hupperReal

/-- The `x₆ = 1` slice objective reaches the maximal value `3`. -/
lemma slice6_isGreatest :
    IsGreatest
      (last_coordinate_slice_values
        (zero_one_knapsack_set (![8, 7, 6, 4, 6, 6] : Fin 6 → ℝ) 22)
        (fun _ : Fin 5 ↦ (1 : ℝ))
        1)
      3 := by
  refine ⟨?_, ?_⟩
  · -- The slice point `(0,0,1,1,1,1)` is feasible and gives partial value `3`.
    refine mem_last_coordinate_slice_values_iff.mpr ?_
    have hlast : (Fin.last 5 : Fin 6) = 5 := by decide
    refine ⟨![0, 0, 1, 1, 1, 1], ?_, ?_, ?_⟩
    · rw [mem_zero_one_knapsack_set_iff]
      constructor
      · intro i
        fin_cases i <;> simp
      · norm_num [Fin.sum_univ_succ]
    · simp [hlast]
    · norm_num [partial_lifting_value_eq_sum, Fin.sum_univ_succ]
  · intro t ht
    rcases mem_last_coordinate_slice_values_iff.mp ht with ⟨x, hxS, hxlast, rfl⟩
    rw [mem_zero_one_knapsack_set_iff] at hxS
    rcases hxS with ⟨hbin, hweight⟩
    rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
    have hupperNat :=
      slice6_nat_sum_le y hy01 (by simpa using hxlast) hweight
    have hupperReal : ∑ i : Fin 5, ((y i.castSucc : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast hupperNat
    -- The partial lifting value is the sum of the first five binary coordinates.
    simpa [partial_lifting_value_eq_sum]
      using hupperReal

/-- The `x₇ = 1` slice objective also reaches the maximal value `3`. -/
lemma slice7_isGreatest :
    IsGreatest
      (last_coordinate_slice_values
        (zero_one_knapsack_set (![8, 7, 6, 4, 6, 6, 6] : Fin 7 → ℝ) 22)
        (fun _ : Fin 6 ↦ (1 : ℝ))
        1)
      3 := by
  refine ⟨?_, ?_⟩
  · -- The witness `(0,0,1,1,1,0,1)` attains the same maximal slice value `3`.
    refine mem_last_coordinate_slice_values_iff.mpr ?_
    have hlast : (Fin.last 6 : Fin 7) = 6 := by decide
    refine ⟨![0, 0, 1, 1, 1, 0, 1], ?_, ?_, ?_⟩
    · rw [mem_zero_one_knapsack_set_iff]
      constructor
      · intro i
        fin_cases i <;> simp
      · norm_num [Fin.sum_univ_succ]
    · simp [hlast]
    · norm_num [partial_lifting_value_eq_sum, Fin.sum_univ_succ]
  · intro t ht
    rcases mem_last_coordinate_slice_values_iff.mp ht with ⟨x, hxS, hxlast, rfl⟩
    rw [mem_zero_one_knapsack_set_iff] at hxS
    rcases hxS with ⟨hbin, hweight⟩
    rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
    have hupperNat :=
      slice7_nat_sum_le y hy01 (by simpa using hxlast) hweight
    have hupperReal : ∑ i : Fin 6, ((y i.castSucc : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast hupperNat
    -- The last-coordinate slice objective is again the sum over the non-last coordinates.
    simpa [partial_lifting_value_eq_sum]
      using hupperReal

/-- The first four items form a minimal cover of the capacity-22 knapsack. -/
theorem cover_isMinimal :
    IsMinimalKnapsackCover weightsNat 22 cover := by
  -- Unfold minimality into the overweight cover inequality plus the four erase checks.
  rw [isMinimalKnapsackCover_iff, isKnapsackCover_iff]
  constructor
  · decide
  · intro i hi
    -- Each omitted-cover sum is one of `17`, `18`, `19`, or `21`.
    fin_cases i
    · decide
    · decide
    · decide
    · decide
    · simp [cover] at hi
    · simp [cover] at hi
    · simp [cover] at hi

/-- The minimal cover inequality `x₁ + x₂ + x₃ + x₄ ≤ 3` defines a facet of the
restricted knapsack polytope where all coordinates outside the cover are zero. -/
theorem cover_inequality_facet_defining :
    facet_defining_inequality
      (cover_restricted_polytope weightsNat 22 cover)
      (cover_indicator cover)
      (cover_inequality_rhs cover) := by
  -- The minimal-cover criterion yields a facet of the restricted polytope.
  exact
    (cover_inequality_facet_defining_iff_minimal_cover
      weightsNat
      22
      weight_le_capacity
      cover
      cover_isMinimal.toIsKnapsackCover).2
      cover_isMinimal

/-- Fixing `x₅ = 1` in the five-item prefix gives an attained maximum of `2` for the sum
of the earlier coordinates, hence lifting coefficient `1` at right-hand side `3`. -/
theorem alpha5_spec :
    last_coordinate_lifting_coefficient
        (zero_one_knapsack_set (![8, 7, 6, 4, 6] : Fin 5 → ℝ) 22)
        (fun _ : Fin 4 ↦ (1 : ℝ))
        3 =
      1 ∧
      IsGreatest
        (last_coordinate_slice_values
          (zero_one_knapsack_set (![8, 7, 6, 4, 6] : Fin 5 → ℝ) 22)
          (fun _ : Fin 4 ↦ (1 : ℝ))
          1)
        2 := by
  refine ⟨?_, slice5_isGreatest⟩
  -- Rewrite the coefficient formula using the computed slice supremum.
  rw [last_coordinate_lifting_coefficient_eq, slice5_isGreatest.csSup_eq]
  norm_num

/-- Fixing `x₆ = 1` in the six-item prefix gives an attained maximum of `3` for the sum
of the earlier coordinates, hence lifting coefficient `0` at right-hand side `3`. -/
theorem alpha6_spec :
    last_coordinate_lifting_coefficient
        (zero_one_knapsack_set (![8, 7, 6, 4, 6, 6] : Fin 6 → ℝ) 22)
        (fun _ : Fin 5 ↦ (1 : ℝ))
        3 =
      0 ∧
      IsGreatest
        (last_coordinate_slice_values
          (zero_one_knapsack_set (![8, 7, 6, 4, 6, 6] : Fin 6 → ℝ) 22)
          (fun _ : Fin 5 ↦ (1 : ℝ))
          1)
        3 := by
  refine ⟨?_, slice6_isGreatest⟩
  -- The slice optimum equals the base right-hand side, so the next coefficient is zero.
  rw [last_coordinate_lifting_coefficient_eq, slice6_isGreatest.csSup_eq]
  norm_num

/-- Fixing `x₇ = 1` in the seven-item knapsack gives an attained maximum of `3` for the sum
of the earlier coordinates, hence lifting coefficient `0` at right-hand side `3`. -/
theorem alpha7_spec :
    last_coordinate_lifting_coefficient
        (zero_one_knapsack_set (![8, 7, 6, 4, 6, 6, 6] : Fin 7 → ℝ) 22)
        (fun _ : Fin 6 ↦ (1 : ℝ))
        3 =
      0 ∧
      IsGreatest
        (last_coordinate_slice_values
          (zero_one_knapsack_set (![8, 7, 6, 4, 6, 6, 6] : Fin 7 → ℝ) 22)
          (fun _ : Fin 6 ↦ (1 : ℝ))
          1)
        3 := by
  refine ⟨?_, slice7_isGreatest⟩
  -- The third lifting step has the same optimal slice value as the second one.
  rw [last_coordinate_lifting_coefficient_eq, slice7_isGreatest.csSup_eq]
  norm_num

/-- The cover right-hand side is `3` because the cover has four elements.
-/
lemma cover_rhs_eq :
    cover_inequality_rhs cover = 3 := by
  -- Expand the cardinality formula for the specific cover `{0,1,2,3}`.
  have hcard : cover.card = 4 := by
    simp [cover]
  rw [cover_inequality_rhs_eq, hcard]
  norm_num

/-- The order `5,6,7` lifting has coefficient vector
`(1,1,1,1,1,0,0)`. -/
lemma liftedCoeffs5_eq :
    liftedCoeffs5 = ![(1 : ℝ), 1, 1, 1, 1, 0, 0] := by
  -- Check the displayed coefficient vector coordinatewise.
  ext j
  fin_cases j <;> simp [liftedCoeffs5, cover,
    lifted_cover_inequality_coeff]

/-- The order `6,5,7` lifting has coefficient vector
`(1,1,1,1,0,1,0)`. -/
lemma liftedCoeffs6_eq :
    liftedCoeffs6 = ![(1 : ℝ), 1, 1, 1, 0, 1, 0] := by
  -- Check the symmetric lifting vector coordinatewise.
  ext j
  fin_cases j <;> simp [liftedCoeffs6, cover,
    lifted_cover_inequality_coeff]

/-- The order `7,5,6` lifting has coefficient vector
`(1,1,1,1,0,0,1)`. -/
lemma liftedCoeffs7_eq :
    liftedCoeffs7 = ![(1 : ℝ), 1, 1, 1, 0, 0, 1] := by
  -- Check the last symmetric lifting vector coordinatewise.
  ext j
  fin_cases j <;> simp [liftedCoeffs7, cover,
    lifted_cover_inequality_coeff]

/-- The displayed fractional lifting has coefficient vector
`(1,1,1,1,1/2,1/2,1/2)`. -/
lemma fractionalLiftedCoeffs_eq :
    fractionalLiftedCoeffs =
      ![(1 : ℝ), 1, 1, 1, (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)] := by
  -- Expand the off-cover coefficients to the displayed fractional values.
  ext j
  fin_cases j <;> simp [fractionalLiftedCoeffs, cover,
    lifted_cover_inequality_coeff]

/-- If a coefficient vector is already `1` on the cover, reapplying
`lifted_cover_inequality_coeff` does nothing. -/
lemma lifted_cover_fixed
    {α : Fin 7 → ℝ}
    (hcover : ∀ j ∈ cover, α j = 1) :
    lifted_cover_inequality_coeff cover α = α := by
  -- Split on cover membership and use the prescribed cover values.
  ext j
  by_cases hj : j ∈ cover
  · simp [lifted_cover_inequality_coeff, hj, hcover j hj]
  · simp [lifted_cover_inequality_coeff, hj]

/-- Every feasible `0/1` point of the knapsack set is automatically a
point of the knapsack polytope. -/
lemma mem_polytope_of_mem_knapsack
    {x : Fin 7 → ℝ}
    (hx : x ∈ zero_one_knapsack_set weights 22) :
    x ∈ zero_one_knapsack_polytope weights 22 := by
  -- The polytope is the convex hull of the feasible set, so every feasible point is a vertex
  -- candidate of that convex hull.
  rw [zero_one_knapsack_polytope_eq_convexHull]
  exact subset_convexHull ℝ _ hx

/-- The real capacity bound for the seven weights gives the expanded weighted-sum bound
in natural arithmetic. -/
lemma weightSum_le_capacity_nat
    (y : Fin 7 → ℕ)
    (hweight : ∑ i, (weightsNat i : ℝ) * (y i : ℝ) ≤ 22) :
    8 * y 0 + 7 * y 1 + 6 * y 2 + 4 * y 3 + 6 * y 4 + 6 * y 5 + 6 * y 6 ≤ 22 := by
  -- Route correction: isolate the expensive `Fin.sum` expansion once so later proofs stay in a
  -- small nat-linear arithmetic world.
  have hweight' := hweight
  norm_num [Fin.sum_univ_succ, weightsNat] at hweight'
  have h3 : (Fin.succ 2 : Fin 7) = 3 := by decide
  have h4 : ((Fin.succ 2).succ : Fin 7) = 4 := by decide
  have h5 : ((Fin.succ 2).succ.succ : Fin 7) = 5 := by decide
  have h6 : ((Fin.succ 2).succ.succ.succ : Fin 7) = 6 := by decide
  rw [h3, h4, h5, h6] at hweight'
  have hweightNat' :
      8 * y 0 + (7 * y 1 + (6 * y 2 + (4 * y 3 + (6 * y 4 + (6 * y 5 + 6 * y 6))))) ≤ 22 := by
    exact_mod_cast hweight'
  omega

/-- Every feasible binary point can activate at most three variables from
the four-cover-plus-one-tail family. -/
lemma coverPlusTail_le_three_of_feasible
    (y : Fin 7 → ℕ)
    (j : Fin 7)
    (hj : j ∉ cover)
    (hy01 : ∀ i, y i ≤ 1)
    (hweight : ∑ i, (weightsNat i : ℝ) * (y i : ℝ) ≤ 22) :
    y 0 + y 1 + y 2 + y 3 + y j ≤ 3 := by
  -- After normalizing the knapsack bound, each off-cover case is a short binary-weight check.
  have hweightNat := weightSum_le_capacity_nat y hweight
  have hy0 := hy01 0
  have hy1 := hy01 1
  have hy2 := hy01 2
  have hy3 := hy01 3
  have hy4 := hy01 4
  have hy5 := hy01 5
  have hy6 := hy01 6
  fin_cases j
  · simp [cover] at hj
  · simp [cover] at hj
  · simp [cover] at hj
  · simp [cover] at hj
  · -- Turning on four variables among `x₁,x₂,x₃,x₄,x₅` would already exceed the capacity.
    have hsum : y 0 + y 1 + y 2 + y 3 + y 4 ≤ 3 := by
      omega
    simpa [Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm] using hsum
  · -- The same weight pattern holds for the symmetric tail variable `x₆`.
    have hsum : y 0 + y 1 + y 2 + y 3 + y 5 ≤ 3 := by
      omega
    simpa [Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm] using hsum
  · -- The third tail variable has the same weight `6`, so the same arithmetic closes.
    have hsum : y 0 + y 1 + y 2 + y 3 + y 6 ≤ 3 := by
      omega
    simpa [Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm] using hsum

/-- If all three tail variables are `1`, then the cover can contribute at
most one additional `1`. -/
lemma coverSum_le_one_of_allThreeTails
    (y : Fin 7 → ℕ)
    (hy01 : ∀ i, y i ≤ 1)
    (hweight : ∑ i, (weightsNat i : ℝ) * (y i : ℝ) ≤ 22)
    (hy4 : y 4 = 1)
    (hy5 : y 5 = 1)
    (hy6 : y 6 = 1) :
    y 0 + y 1 + y 2 + y 3 ≤ 1 := by
  -- The three active tail variables already use weight `18`, leaving capacity `4` for the cover.
  have hweightNat := weightSum_le_capacity_nat y hweight
  have hy0 := hy01 0
  have hy1 := hy01 1
  have hy2 := hy01 2
  have hy3 := hy01 3
  have hsum : y 0 + y 1 + y 2 + y 3 ≤ 1 := by
    omega
  simpa [Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm] using hsum

/-- The lifted inequality `x₁ + x₂ + x₃ + x₄ + x₅ ≤ 3` is valid on the
binary knapsack set. -/
lemma liftedCoeffs5_valid :
    is_valid_inequality
      (zero_one_knapsack_set weights 22)
      liftedCoeffs5
      3 := by
  rw [is_valid_inequality_iff]
  intro x hx
  rcases (mem_zero_one_knapsack_set_iff weights 22 x).mp hx with ⟨hbin, hweight⟩
  rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
  -- Route correction: use the shared off-cover tail lemma instead of re-expanding the same
  -- seven-variable dot product inside each validity proof.
  have hupperNat :=
    coverPlusTail_le_three_of_feasible y 4
      (by simp [cover])
      hy01
      hweight
  have hupperReal : (y 0 : ℝ) + y 1 + y 2 + y 3 + y 4 ≤ 3 := by
    exact_mod_cast hupperNat
  have h3 : (Fin.succ 2 : Fin 7) = 3 := by decide
  have h4 : ((Fin.succ 2).succ : Fin 7) = 4 := by decide
  calc
    liftedCoeffs5 ⬝ᵥ (fun i ↦ (y i : ℝ))
        = (y 0 : ℝ) + y 1 + y 2 + y 3 + y 4 := by
            rw [liftedCoeffs5_eq]
            norm_num [dotProduct, Fin.sum_univ_succ]
            rw [h3, h4]
            ring
    _ ≤ 3 := hupperReal

/-- The lifted inequality `x₁ + x₂ + x₃ + x₄ + x₆ ≤ 3` is valid on the
binary knapsack set. -/
lemma liftedCoeffs6_valid :
    is_valid_inequality
      (zero_one_knapsack_set weights 22)
      liftedCoeffs6
      3 := by
  rw [is_valid_inequality_iff]
  intro x hx
  rcases (mem_zero_one_knapsack_set_iff weights 22 x).mp hx with ⟨hbin, hweight⟩
  rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
  -- The symmetric `x₆` inequality is the same off-cover arithmetic with tail index `5`.
  have hupperNat :=
    coverPlusTail_le_three_of_feasible y 5
      (by simp [cover])
      hy01
      hweight
  have hupperReal : (y 0 : ℝ) + y 1 + y 2 + y 3 + y 5 ≤ 3 := by
    exact_mod_cast hupperNat
  have h3 : (Fin.succ 2 : Fin 7) = 3 := by decide
  have h5 : ((Fin.succ 2).succ.succ : Fin 7) = 5 := by decide
  calc
    liftedCoeffs6 ⬝ᵥ (fun i ↦ (y i : ℝ))
        = (y 0 : ℝ) + y 1 + y 2 + y 3 + y 5 := by
            rw [liftedCoeffs6_eq]
            norm_num [dotProduct, Fin.sum_univ_succ]
            rw [h3, h5]
            ring
    _ ≤ 3 := hupperReal

/-- The lifted inequality `x₁ + x₂ + x₃ + x₄ + x₇ ≤ 3` is valid on the
binary knapsack set. -/
lemma liftedCoeffs7_valid :
    is_valid_inequality
      (zero_one_knapsack_set weights 22)
      liftedCoeffs7
      3 := by
  rw [is_valid_inequality_iff]
  intro x hx
  rcases (mem_zero_one_knapsack_set_iff weights 22 x).mp hx with ⟨hbin, hweight⟩
  rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
  -- The third integral lifting is the same argument for the final off-cover coordinate.
  have hupperNat :=
    coverPlusTail_le_three_of_feasible y 6
      (by simp [cover])
      hy01
      hweight
  have hupperReal : (y 0 : ℝ) + y 1 + y 2 + y 3 + y 6 ≤ 3 := by
    exact_mod_cast hupperNat
  have h3 : (Fin.succ 2 : Fin 7) = 3 := by decide
  have h6 : ((Fin.succ 2).succ.succ.succ : Fin 7) = 6 := by decide
  calc
    liftedCoeffs7 ⬝ᵥ (fun i ↦ (y i : ℝ))
        = (y 0 : ℝ) + y 1 + y 2 + y 3 + y 6 := by
            rw [liftedCoeffs7_eq]
            norm_num [dotProduct, Fin.sum_univ_succ]
            rw [h3, h6]
            ring
    _ ≤ 3 := hupperReal

/-- The fractional lifting
`x₁ + x₂ + x₃ + x₄ + 0.5 x₅ + 0.5 x₆ + 0.5 x₇ ≤ 3` is valid on the binary knapsack set. -/
lemma fractionalLiftedCoeffs_valid :
    is_valid_inequality
      (zero_one_knapsack_set weights 22)
      fractionalLiftedCoeffs
      3 := by
  rw [is_valid_inequality_iff]
  intro x hx
  rcases (mem_zero_one_knapsack_set_iff weights 22 x).mp hx with ⟨hbin, hweight⟩
  rcases ReasLib.Optimization.IntegerProgramming.exists_natCast_eq_of_binaryCoords hbin with ⟨y, hy01, rfl⟩
  have hweightNat := weightSum_le_capacity_nat y hweight
  have hy0 := hy01 0
  have hy1 := hy01 1
  have hy2 := hy01 2
  have hy3 := hy01 3
  have hy4 := hy01 4
  have hy5 := hy01 5
  have hy6 := hy01 6
  have hcover4 :=
    coverPlusTail_le_three_of_feasible y 4
      (by simp [cover])
      hy01
      hweight
  have hcover5 :=
    coverPlusTail_le_three_of_feasible y 5
      (by simp [cover])
      hy01
      hweight
  have hcover6 :=
    coverPlusTail_le_three_of_feasible y 6
      (by simp [cover])
      hy01
      hweight
  have hy4_cases : y 4 = 0 ∨ y 4 = 1 := by omega
  have hy5_cases : y 5 = 0 ∨ y 5 = 1 := by omega
  have hy6_cases : y 6 = 0 ∨ y 6 = 1 := by omega
  -- Route correction: split by the number of active tail variables instead of asking one global
  -- `omega` call to rediscover the residual-capacity argument.
  have hdoubleNat :
      2 * (y 0 + y 1 + y 2 + y 3) + y 4 + y 5 + y 6 ≤ 6 := by
    rcases hy4_cases with h4 | h4 <;> rcases hy5_cases with h5 | h5 <;> rcases hy6_cases with h6 | h6
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hcover := coverSum_le_one_of_allThreeTails y hy01 hweight h4 h5 h6
      omega
  have hdoubleReal :
      (2 : ℝ) * ((y 0 : ℝ) + y 1 + y 2 + y 3) + y 4 + y 5 + y 6 ≤ 6 := by
    exact_mod_cast hdoubleNat
  have hupperReal :
      (y 0 : ℝ) + y 1 + y 2 + y 3 +
          (1 / 2 : ℝ) * y 4 + (1 / 2 : ℝ) * y 5 + (1 / 2 : ℝ) * y 6 ≤ 3 := by
    nlinarith
  have h3 : (Fin.succ 2 : Fin 7) = 3 := by decide
  have h4 : ((Fin.succ 2).succ : Fin 7) = 4 := by decide
  have h5 : ((Fin.succ 2).succ.succ : Fin 7) = 5 := by decide
  have h6 : ((Fin.succ 2).succ.succ.succ : Fin 7) = 6 := by decide
  calc
    fractionalLiftedCoeffs ⬝ᵥ (fun i ↦ (y i : ℝ))
        = (y 0 : ℝ) + y 1 + y 2 + y 3 +
            (1 / 2 : ℝ) * y 4 + (1 / 2 : ℝ) * y 5 + (1 / 2 : ℝ) * y 6 := by
            rw [fractionalLiftedCoeffs_eq]
            norm_num [dotProduct, Fin.sum_univ_succ]
            rw [h3, h4, h5, h6]
            ring
    _ ≤ 3 := hupperReal

/-- The ambient seven-variable knapsack polytope has affine dimension `7`
because no item is overweight. -/
lemma polytope_finrank_direction :
    Module.finrank ℝ
      (affineSpan ℝ (zero_one_knapsack_polytope weights 22)).direction = 7 := by
  have hnonneg (j : Fin 7) : 0 ≤ weights j := Nat.cast_nonneg (weightsNat j)
  have hover : zero_one_knapsack_overweight_indices weights 22 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    rw [zero_one_knapsack_overweight_indices, Finset.mem_filter] at hj
    have hle : weights j ≤ 22 := by exact_mod_cast weight_le_capacity j
    exact (not_lt_of_ge hle) hj.2
  rw [zero_one_knapsack_polytope_finrank_direction_affineSpan weights 22 hnonneg (by norm_num),
    hover, Finset.card_empty, Nat.sub_zero]

/-- The dot product with a coefficient vector viewed as a linear map. -/
private def dotProductLinearMap (c : Fin 7 → ℝ) :
    (Fin 7 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, c j • LinearMap.proj j

/-- `dotProductLinearMap c` evaluates as `c ⬝ᵥ x`. -/
private lemma dotProductLinearMap_apply
    (c x : Fin 7 → ℝ) :
    dotProductLinearMap c x = c ⬝ᵥ x := by
  -- The linear map is the coordinatewise dot product.
  simp [dotProductLinearMap, dotProduct]

/-- A nonzero linear functional on `ℝ^7` has a six-dimensional kernel. -/
private lemma finrank_ker_eq_six
    {L : (Fin 7 → ℝ) →ₗ[ℝ] ℝ}
    (hL : L ≠ 0) :
    Module.finrank ℝ (LinearMap.ker L) = 6 := by
  let f : Module.Dual ℝ (Fin 7 → ℝ) := L
  have hf : f ≠ 0 := by
    simpa [f] using hL
  have hker_add_one :
      Module.finrank ℝ (LinearMap.ker L) + 1 = Fintype.card (Fin 7) := by
    simpa [f, Module.finrank_fintype_fun_eq_card] using f.finrank_ker_add_one_of_ne_zero hf
  norm_num at hker_add_one
  omega

/-- The direction of a nonempty equality face lies in the kernel of the
defining dot-product functional. -/
private lemma face_direction_le_ker
    {P : Set (Fin 7 → ℝ)}
    {c x₀ : Fin 7 → ℝ}
    {δ : ℝ}
    (hx₀ : x₀ ∈ face_set P c δ) :
    (affineSpan ℝ (face_set P c δ)).direction ≤
      LinearMap.ker (dotProductLinearMap c) := by
  let F : Set (Fin 7 → ℝ) := face_set P c δ
  let H : AffineSubspace ℝ (Fin 7 → ℝ) :=
    AffineSubspace.mk' x₀ (LinearMap.ker (dotProductLinearMap c))
  have hx₀_eq : c ⬝ᵥ x₀ = δ := (mem_face_set_iff.mp hx₀).2
  have hF_le_H : F ⊆ H := by
    intro x hx
    -- Equalities at two points differ by a kernel vector.
    change x -ᵥ x₀ ∈ LinearMap.ker (dotProductLinearMap c)
    refine LinearMap.mem_ker.2 ?_
    rcases hx with ⟨_, hx_eq⟩
    rw [mem_linear_hyperplane_iff] at hx_eq
    simp [dotProductLinearMap_apply, vsub_eq_sub, hx_eq, hx₀_eq]
  have h_aff_le : affineSpan ℝ F ≤ H := (affineSpan_le).2 hF_le_H
  -- Passing from affine subspaces to directions identifies the desired kernel containment.
  simpa [F, H] using
    (AffineSubspace.direction_le h_aff_le :
      (affineSpan ℝ F).direction ≤ H.direction)

/-- An equality face containing seven affinely independent points has dimension six
when its defining linear functional is nonzero. -/
private lemma face_finrank_eq_six_of_affineIndependent
    {c : Fin 7 → ℝ}
    {p : Fin 7 → Fin 7 → ℝ}
    (hp_range :
      Set.range p ⊆
        face_set
          (zero_one_knapsack_polytope weights 22)
          c
          3)
    (hp_aff : AffineIndependent ℝ p)
    (hL_ne : dotProductLinearMap c ≠ 0) :
    Module.finrank ℝ
      (affineSpan ℝ
        (face_set
          (zero_one_knapsack_polytope weights 22)
          c
          3)).direction = 6 := by
  have hL_eq : dotProductBilin ℝ ℝ c = dotProductLinearMap c := by
    apply LinearMap.ext
    intro x
    rw [dotProductBilin_apply_apply, dotProductLinearMap_apply]
  have hc : c ≠ 0 := by
    intro hc
    exact hL_ne (hL_eq.symm.trans (by simp [hc]))
  have hdim := finrank_direction_face_set_add_one_of_affineIndependent hc hp_range hp_aff
  exact Nat.add_right_cancel (show _ + 1 = 6 + 1 from hdim)

/-- A valid equality face in the seven-variable knapsack polytope is a
facet once it contains seven affinely independent tight points. -/
private lemma face_isFacetOf_of_affineIndependent
    {c : Fin 7 → ℝ}
    {p : Fin 7 → Fin 7 → ℝ}
    (hvalid :
      is_valid_inequality
        (zero_one_knapsack_set weights 22)
        c
        3)
    (hp_range :
      Set.range p ⊆
        face_set
          (zero_one_knapsack_polytope weights 22)
          c
          3)
    (hp_aff : AffineIndependent ℝ p)
    (hL_ne : dotProductLinearMap c ≠ 0) :
    IsFacetOf
      (zero_one_knapsack_polytope weights 22)
      (face_set
        (zero_one_knapsack_polytope weights 22)
        c
        3) := by
  let F : Set (Fin 7 → ℝ) :=
    face_set
      (zero_one_knapsack_polytope weights 22)
      c
      3
  have hvalidHull :
      is_valid_inequality
        (zero_one_knapsack_polytope weights 22)
        c
        3 := by
    -- Validity on the binary set extends to validity on its convex hull.
    rw [zero_one_knapsack_polytope_eq_convexHull]
    exact (is_valid_inequality_convexHull_iff).2 hvalid
  have hF_nonempty : F.Nonempty := by
    -- One point from the tight family witnesses nonemptiness of the equality face.
    exact ⟨p 0, hp_range ⟨0, rfl⟩⟩
  have hF_exposed : IsExposed ℝ (zero_one_knapsack_polytope weights 22) F := by
    -- Equality faces of valid inequalities are exposed.
    simpa [F] using isExposed_face_set_of_valid_inequality hvalidHull
  have hF_dim :
      Module.finrank ℝ (affineSpan ℝ F).direction = 6 := by
    -- The tight affine-independent family gives the codimension-one face dimension.
    exact face_finrank_eq_six_of_affineIndependent hp_range hp_aff hL_ne
  rw [isFacetOf_iff]
  refine ⟨hF_nonempty, hF_exposed, ?_⟩
  -- The equality face dimension `6` is exactly one less than the ambient dimension `7`.
  simp [F, hF_dim, polytope_finrank_direction]

/-- Every omit-one cover point is tight for any coefficient vector that
is `1` on the cover. -/
lemma omitPoint_mem_face_of_coverCoeffs
    {c : Fin 7 → ℝ}
    (hcover : ∀ j ∈ cover, c j = 1)
    {j : Fin 7}
    (hj : j ∈ cover) :
    omitPoint cover j ∈
      face_set
        (zero_one_knapsack_polytope weights 22)
        c
        3 := by
  rw [mem_face_set_iff]
  constructor
  · -- Minimal-cover omit points are feasible binary knapsack points, hence polytope vertices.
    exact
      mem_polytope_of_mem_knapsack
        (omitPoint_mem_zeroOneKnapsackSet
          weightsNat
          22
          cover
          cover_isMinimal
          hj)
  · -- The omit-one point keeps exactly the three remaining cover coefficients active.
    rw [omitPoint_dot_eq_sum_erase]
    calc
      (cover.erase j).sum c
          = (cover.erase j).sum (fun _ ↦ (1 : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact hcover i (Finset.mem_of_mem_erase hi)
      _ = cover_inequality_rhs cover := by
            simpa [cover_inequality_rhs_eq] using
              (Finset.cast_card_erase_of_mem (R := ℝ) hj)
      _ = 3 := cover_rhs_eq

/-- A displayed nonzero coefficient forces the equality-face functional to
be nontrivial. -/
private lemma dotProductLinearMap_ne_zero_of_coeff
    {c : Fin 7 → ℝ}
    {j : Fin 7}
    (hj : c j ≠ 0) :
    dotProductLinearMap c ≠ 0 := by
  -- Evaluate the functional on the `j`th basis vector to detect the nonzero coefficient.
  intro hzero
  have hcoord :=
    congrArg (fun L : (Fin 7 → ℝ) →ₗ[ℝ] ℝ ↦ L (Pi.single j 1)) hzero
  simp [dotProductLinearMap_apply] at hcoord
  exact hj hcoord

/-- A feasible binary point with tight left-hand side belongs to the
corresponding equality face of the knapsack polytope. -/
private lemma mem_face_of_tight_knapsack_point
    {c x : Fin 7 → ℝ}
    (hx : x ∈ zero_one_knapsack_set weights 22)
    (htight : c ⬝ᵥ x = 3) :
    x ∈ face_set (zero_one_knapsack_polytope weights 22) c 3 := by
  rw [mem_face_set_iff]
  -- Move the binary witness into the convex hull, then keep the supplied equality.
  exact ⟨mem_polytope_of_mem_knapsack hx, htight⟩

/-- The inequality `x₁ + x₂ + x₃ + x₄ + x₅ ≤ 3` obtained with lifting order
`5,6,7` is a facet-defining lifting of the cover inequality. -/
theorem liftedCoeffs5_facet_defining :
    liftedCoeffs5 ∈
      facet_defining_liftings_of_cover_inequality
        weights
        22
        cover := by
  let p : Fin 7 → Fin 7 → ℝ :=
    ![omitPoint cover 3,
      omitPoint cover 0,
      omitPoint cover 1,
      omitPoint cover 2,
      ![(0 : ℝ), 0, 1, 1, 1, 0, 0],
      ![(0 : ℝ), 0, 1, 1, 1, 1, 0],
      ![(0 : ℝ), 0, 1, 1, 1, 0, 1]]
  have hcover :
      ∀ j ∈ cover, liftedCoeffs5 j = 1 := by
    intro j hj
    simpa [liftedCoeffs5] using
      (lifted_cover_inequality_coeff_of_mem
        (C := cover)
        (α := ![(0 : ℝ), 0, 0, 0, 1, 0, 0])
        (j := j)
        hj)
  have hp_range :
      Set.range p ⊆
        face_set
          (zero_one_knapsack_polytope weights 22)
          liftedCoeffs5
          3 := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · -- The shared omit-one bridge supplies the common tight cover points.
      exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · -- Route correction: the three non-cover witnesses are checked directly in the full face.
      simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs5)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 0, 0])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs5_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs5)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 1, 0])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs5_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs5)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 0, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs5_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
  have hp_aff : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_tail_sub]
    let u0 : Fin 7 → ℝ := ![(-1 : ℝ), 0, 0, 1, 0, 0, 0]
    let u1 : Fin 7 → ℝ := ![(0 : ℝ), -1, 0, 1, 0, 0, 0]
    let u2 : Fin 7 → ℝ := ![(0 : ℝ), 0, -1, 1, 0, 0, 0]
    let u3 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 0, 0]
    let u4 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 1, 0]
    let u5 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 0, 1]
    have htail :
        (fun i : Fin 6 ↦ p i.succ - p 0) = ![u0, u1, u2, u3, u4, u5] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, u0, u1, u2, u3, u4, u5, omitPoint, cover]
    rw [htail]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h6coord := congrArg (fun x : Fin 7 → ℝ ↦ x 6) hg
    have h5coord := congrArg (fun x : Fin 7 → ℝ ↦ x 5) hg
    have h4coord := congrArg (fun x : Fin 7 → ℝ ↦ x 4) hg
    have h2coord := congrArg (fun x : Fin 7 → ℝ ↦ x 2) hg
    have h1coord := congrArg (fun x : Fin 7 → ℝ ↦ x 1) hg
    have h0coord := congrArg (fun x : Fin 7 → ℝ ↦ x 0) hg
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h6coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h5coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h4coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h2coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h1coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h0coord
    have h5zero : g 5 = 0 := by simpa using h6coord
    have h4zero : g 4 = 0 := by simpa [h5zero] using h5coord
    have h3zero : g 3 = 0 := by linarith [h4coord, h4zero, h5zero]
    have h2zero : g 2 = 0 := by simpa using h2coord
    have h1zero : g 1 = 0 := by linarith [h1coord, h3zero, h4zero, h5zero]
    have h0zero : g 0 = 0 := by linarith [h0coord, h3zero, h4zero, h5zero]
    fin_cases i
    · exact h0zero
    · exact h1zero
    · exact h2zero
    · exact h3zero
    · exact h4zero
    · exact h5zero
  have hL_ne : dotProductLinearMap liftedCoeffs5 ≠ 0 :=
    dotProductLinearMap_ne_zero_of_coeff (j := 0) (by
      rw [liftedCoeffs5_eq]
      norm_num)
  -- The existing face-to-facet wrapper closes the lifted-cover owner once the tight family is set up.
  refine (mem_facet_defining_liftings_of_cover_inequality_iff).2 ?_
  simpa [lifted_cover_face, cover_rhs_eq, lifted_cover_fixed hcover] using
    face_isFacetOf_of_affineIndependent
      liftedCoeffs5_valid
      hp_range
      hp_aff
      hL_ne

/-- The inequality `x₁ + x₂ + x₃ + x₄ + x₆ ≤ 3` obtained with lifting order
`6,5,7` is a facet-defining lifting of the cover inequality. -/
theorem liftedCoeffs6_facet_defining :
    liftedCoeffs6 ∈
      facet_defining_liftings_of_cover_inequality
        weights
        22
        cover := by
  let p : Fin 7 → Fin 7 → ℝ :=
    ![omitPoint cover 3,
      omitPoint cover 0,
      omitPoint cover 1,
      omitPoint cover 2,
      ![(0 : ℝ), 0, 1, 1, 0, 1, 0],
      ![(0 : ℝ), 0, 1, 1, 1, 1, 0],
      ![(0 : ℝ), 0, 1, 1, 0, 1, 1]]
  have hcover :
      ∀ j ∈ cover, liftedCoeffs6 j = 1 := by
    intro j hj
    simpa [liftedCoeffs6] using
      (lifted_cover_inequality_coeff_of_mem
        (C := cover)
        (α := ![(0 : ℝ), 0, 0, 0, 0, 1, 0])
        (j := j)
        hj)
  have hp_range :
      Set.range p ⊆
        face_set
          (zero_one_knapsack_polytope weights 22)
          liftedCoeffs6
          3 := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs6)
          (x := ![(0 : ℝ), 0, 1, 1, 0, 1, 0])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs6_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs6)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 1, 0])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs6_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs6)
          (x := ![(0 : ℝ), 0, 1, 1, 0, 1, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs6_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
  have hp_aff : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_tail_sub]
    let u0 : Fin 7 → ℝ := ![(-1 : ℝ), 0, 0, 1, 0, 0, 0]
    let u1 : Fin 7 → ℝ := ![(0 : ℝ), -1, 0, 1, 0, 0, 0]
    let u2 : Fin 7 → ℝ := ![(0 : ℝ), 0, -1, 1, 0, 0, 0]
    let u3 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 0, 1, 0]
    let u4 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 1, 0]
    let u5 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 0, 1, 1]
    have htail :
        (fun i : Fin 6 ↦ p i.succ - p 0) = ![u0, u1, u2, u3, u4, u5] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, u0, u1, u2, u3, u4, u5, omitPoint, cover]
    rw [htail]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h6coord := congrArg (fun x : Fin 7 → ℝ ↦ x 6) hg
    have h4coord := congrArg (fun x : Fin 7 → ℝ ↦ x 4) hg
    have h5coord := congrArg (fun x : Fin 7 → ℝ ↦ x 5) hg
    have h2coord := congrArg (fun x : Fin 7 → ℝ ↦ x 2) hg
    have h1coord := congrArg (fun x : Fin 7 → ℝ ↦ x 1) hg
    have h0coord := congrArg (fun x : Fin 7 → ℝ ↦ x 0) hg
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h6coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h4coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h5coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h2coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h1coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h0coord
    have h5zero : g 5 = 0 := by simpa using h6coord
    have h4zero : g 4 = 0 := by simpa [h5zero] using h4coord
    have h3zero : g 3 = 0 := by linarith [h5coord, h4zero, h5zero]
    have h2zero : g 2 = 0 := by simpa using h2coord
    have h1zero : g 1 = 0 := by linarith [h1coord, h3zero, h4zero, h5zero]
    have h0zero : g 0 = 0 := by linarith [h0coord, h3zero, h4zero, h5zero]
    fin_cases i
    · exact h0zero
    · exact h1zero
    · exact h2zero
    · exact h3zero
    · exact h4zero
    · exact h5zero
  have hL_ne : dotProductLinearMap liftedCoeffs6 ≠ 0 :=
    dotProductLinearMap_ne_zero_of_coeff (j := 0) (by
      rw [liftedCoeffs6_eq]
      norm_num)
  refine (mem_facet_defining_liftings_of_cover_inequality_iff).2 ?_
  simpa [lifted_cover_face, cover_rhs_eq, lifted_cover_fixed hcover] using
    face_isFacetOf_of_affineIndependent
      liftedCoeffs6_valid
      hp_range
      hp_aff
      hL_ne

/-- The inequality `x₁ + x₂ + x₃ + x₄ + x₇ ≤ 3` obtained with lifting order
`7,5,6` is a facet-defining lifting of the cover inequality. -/
theorem liftedCoeffs7_facet_defining :
    liftedCoeffs7 ∈
      facet_defining_liftings_of_cover_inequality
        weights
        22
        cover := by
  let p : Fin 7 → Fin 7 → ℝ :=
    ![omitPoint cover 3,
      omitPoint cover 0,
      omitPoint cover 1,
      omitPoint cover 2,
      ![(0 : ℝ), 0, 1, 1, 0, 0, 1],
      ![(0 : ℝ), 0, 1, 1, 1, 0, 1],
      ![(0 : ℝ), 0, 1, 1, 0, 1, 1]]
  have hcover :
      ∀ j ∈ cover, liftedCoeffs7 j = 1 := by
    intro j hj
    simpa [liftedCoeffs7] using
      (lifted_cover_inequality_coeff_of_mem
        (C := cover)
        (α := ![(0 : ℝ), 0, 0, 0, 0, 0, 1])
        (j := j)
        hj)
  have hp_range :
      Set.range p ⊆
        face_set
          (zero_one_knapsack_polytope weights 22)
          liftedCoeffs7
          3 := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs7)
          (x := ![(0 : ℝ), 0, 1, 1, 0, 0, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs7_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs7)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 0, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs7_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := liftedCoeffs7)
          (x := ![(0 : ℝ), 0, 1, 1, 0, 1, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [liftedCoeffs7_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
  have hp_aff : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_tail_sub]
    let u0 : Fin 7 → ℝ := ![(-1 : ℝ), 0, 0, 1, 0, 0, 0]
    let u1 : Fin 7 → ℝ := ![(0 : ℝ), -1, 0, 1, 0, 0, 0]
    let u2 : Fin 7 → ℝ := ![(0 : ℝ), 0, -1, 1, 0, 0, 0]
    let u3 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 0, 0, 1]
    let u4 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 0, 1]
    let u5 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 0, 1, 1]
    have htail :
        (fun i : Fin 6 ↦ p i.succ - p 0) = ![u0, u1, u2, u3, u4, u5] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, u0, u1, u2, u3, u4, u5, omitPoint, cover]
    rw [htail]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h4coord := congrArg (fun x : Fin 7 → ℝ ↦ x 4) hg
    have h5coord := congrArg (fun x : Fin 7 → ℝ ↦ x 5) hg
    have h6coord := congrArg (fun x : Fin 7 → ℝ ↦ x 6) hg
    have h2coord := congrArg (fun x : Fin 7 → ℝ ↦ x 2) hg
    have h1coord := congrArg (fun x : Fin 7 → ℝ ↦ x 1) hg
    have h0coord := congrArg (fun x : Fin 7 → ℝ ↦ x 0) hg
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h4coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h5coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h6coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h2coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h1coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h0coord
    have h4zero : g 4 = 0 := by simpa using h4coord
    have h5zero : g 5 = 0 := by simpa [h4zero] using h5coord
    have h3zero : g 3 = 0 := by linarith [h6coord, h4zero, h5zero]
    have h2zero : g 2 = 0 := by simpa using h2coord
    have h1zero : g 1 = 0 := by linarith [h1coord, h3zero, h4zero, h5zero]
    have h0zero : g 0 = 0 := by linarith [h0coord, h3zero, h4zero, h5zero]
    fin_cases i
    · exact h0zero
    · exact h1zero
    · exact h2zero
    · exact h3zero
    · exact h4zero
    · exact h5zero
  have hL_ne : dotProductLinearMap liftedCoeffs7 ≠ 0 :=
    dotProductLinearMap_ne_zero_of_coeff (j := 0) (by
      rw [liftedCoeffs7_eq]
      norm_num)
  refine (mem_facet_defining_liftings_of_cover_inequality_iff).2 ?_
  simpa [lifted_cover_face, cover_rhs_eq, lifted_cover_fixed hcover] using
    face_isFacetOf_of_affineIndependent
      liftedCoeffs7_valid
      hp_range
      hp_aff
      hL_ne

/-- The inequality `x₁ + x₂ + x₃ + x₄ + (x₅ + x₆ + x₇) / 2 ≤ 3` is a facet-defining
lifting of the minimal cover inequality on the first four items. -/
theorem fractionalLiftedCoeffs_facet_defining :
    fractionalLiftedCoeffs ∈
      facet_defining_liftings_of_cover_inequality
        weights
        22
        cover := by
  let p : Fin 7 → Fin 7 → ℝ :=
    ![omitPoint cover 3,
      omitPoint cover 0,
      omitPoint cover 1,
      omitPoint cover 2,
      ![(0 : ℝ), 0, 1, 1, 1, 1, 0],
      ![(0 : ℝ), 0, 1, 1, 1, 0, 1],
      ![(0 : ℝ), 0, 1, 1, 0, 1, 1]]
  have hcover :
      ∀ j ∈ cover, fractionalLiftedCoeffs j = 1 := by
    intro j hj
    simpa [fractionalLiftedCoeffs] using
      (lifted_cover_inequality_coeff_of_mem
        (C := cover)
        (α := ![(0 : ℝ), 0, 0, 0, (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)])
        (j := j)
        hj)
  have hp_range :
      Set.range p ⊆
        face_set
          (zero_one_knapsack_polytope weights 22)
          fractionalLiftedCoeffs
          3 := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · exact omitPoint_mem_face_of_coverCoeffs hcover (by simp [cover])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := fractionalLiftedCoeffs)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 1, 0])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [fractionalLiftedCoeffs_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := fractionalLiftedCoeffs)
          (x := ![(0 : ℝ), 0, 1, 1, 1, 0, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [fractionalLiftedCoeffs_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
    · simpa [p] using
        mem_face_of_tight_knapsack_point
          (c := fractionalLiftedCoeffs)
          (x := ![(0 : ℝ), 0, 1, 1, 0, 1, 1])
          (by
          rw [mem_zero_one_knapsack_set_iff]
          constructor
          · intro j
            fin_cases j <;> simp
          · norm_num [Fin.sum_univ_succ, weights, weightsNat])
          (by
            rw [fractionalLiftedCoeffs_eq]
            norm_num [dotProduct, Fin.sum_univ_succ])
  have hp_aff : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_tail_sub]
    let u0 : Fin 7 → ℝ := ![(-1 : ℝ), 0, 0, 1, 0, 0, 0]
    let u1 : Fin 7 → ℝ := ![(0 : ℝ), -1, 0, 1, 0, 0, 0]
    let u2 : Fin 7 → ℝ := ![(0 : ℝ), 0, -1, 1, 0, 0, 0]
    let u3 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 1, 0]
    let u4 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1, 0, 1]
    let u5 : Fin 7 → ℝ := ![(-1 : ℝ), -1, 0, 1, 0, 1, 1]
    have htail :
        (fun i : Fin 6 ↦ p i.succ - p 0) = ![u0, u1, u2, u3, u4, u5] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, u0, u1, u2, u3, u4, u5, omitPoint, cover]
    rw [htail]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h6coord := congrArg (fun x : Fin 7 → ℝ ↦ x 6) hg
    have h5coord := congrArg (fun x : Fin 7 → ℝ ↦ x 5) hg
    have h4coord := congrArg (fun x : Fin 7 → ℝ ↦ x 4) hg
    have h2coord := congrArg (fun x : Fin 7 → ℝ ↦ x 2) hg
    have h1coord := congrArg (fun x : Fin 7 → ℝ ↦ x 1) hg
    have h0coord := congrArg (fun x : Fin 7 → ℝ ↦ x 0) hg
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h6coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h5coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h4coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h2coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h1coord
    simp [Fin.sum_univ_succ, u0, u1, u2, u3, u4, u5] at h0coord
    have h3zero : g 3 = 0 := by linarith [h4coord, h5coord, h6coord]
    have h4zero : g 4 = 0 := by linarith [h4coord, h5coord, h6coord]
    have h5zero : g 5 = 0 := by linarith [h4coord, h5coord, h6coord]
    have h2zero : g 2 = 0 := by simpa using h2coord
    have h1zero : g 1 = 0 := by linarith [h1coord, h3zero, h4zero, h5zero]
    have h0zero : g 0 = 0 := by linarith [h0coord, h3zero, h4zero, h5zero]
    fin_cases i
    · exact h0zero
    · exact h1zero
    · exact h2zero
    · exact h3zero
    · exact h4zero
    · exact h5zero
  have hL_ne : dotProductLinearMap fractionalLiftedCoeffs ≠ 0 :=
    dotProductLinearMap_ne_zero_of_coeff (j := 0) (by
      rw [fractionalLiftedCoeffs_eq]
      norm_num)
  refine (mem_facet_defining_liftings_of_cover_inequality_iff).2 ?_
  simpa [lifted_cover_face, cover_rhs_eq, lifted_cover_fixed hcover] using
    face_isFacetOf_of_affineIndependent
      fractionalLiftedCoeffs_valid
      hp_range
      hp_aff
      hL_ne

/-- The fractional lifting cannot equal a lifting with integer coefficients on all three
items outside the cover. -/
theorem fractional_lifting_obstruction :
    ¬ ∃ α5 α6 α7 : ℤ,
      fractionalLiftedCoeffs =
        lifted_cover_inequality_coeff
          cover
          ![(0 : ℝ), 0, 0, 0, (α5 : ℝ), (α6 : ℝ), (α7 : ℝ)] := by
  rintro ⟨α5, α6, α7, hα⟩
  have hcoord := congrArg (fun v ↦ v 4) hα
  -- Evaluating at the first off-cover coordinate forces an integer to equal `1 / 2`.
  simp [fractionalLiftedCoeffs, cover,
    lifted_cover_inequality_coeff] at hcoord
  have hdouble : (1 : ℤ) = 2 * α5 := by
    have hdoubleReal : (1 : ℝ) = 2 * (α5 : ℝ) := by
      nlinarith [hcoord]
    exact_mod_cast hdoubleReal
  omega

open SequenceIndependentLifting

/-- Each item outside the cover of the capacity-22 knapsack has weight six. -/
theorem weight_eq_six_of_not_mem_cover
    {j : Fin 7}
    (hj : j ∉ cover) :
    weights j = 6 := by
  fin_cases j <;> simp [cover, weights, weightsNat] at hj ⊢

/-- Each item in the cover of the capacity-22 knapsack has nonnegative weight. -/
theorem weight_nonneg_of_mem_cover
    {j : Fin 7}
    (hj : j ∈ cover) :
    0 ≤ weights j := by
  exact Nat.cast_nonneg (weightsNat j)

/-- The weight of each item outside the cover lies in the closed interval `[0,22]`. -/
theorem weight_mem_Icc_of_not_mem_cover
    {j : Fin 7}
    (hj : j ∉ cover) :
    weights j ∈ Set.Icc (0 : ℝ) (22 : ℝ) := by
  rw [weight_eq_six_of_not_mem_cover hj]
  norm_num

/-- The all-ones base coefficients on the cover agree with the cover coefficients
obtained by assigning zero outside the cover. -/
theorem baseCoeffsOnes_eq_liftedCoverZero :
    base_coefficients cover (fun _ : Fin 7 ↦ (1 : ℝ)) =
      lifted_cover_inequality_coeff cover 0 := by
  funext j
  by_cases hj : j ∈ cover
  · rw [base_coefficients_apply_of_mem hj, lifted_cover_inequality_coeff_of_mem hj]
  · rw [base_coefficients_apply_of_not_mem hj, lifted_cover_inequality_coeff_of_not_mem hj,
      Pi.zero_apply]

/-- If the lifting profile takes the value one half at weight six, the profile-generated
coefficients agree with `fractionalLiftedCoeffs`. -/
theorem profileLiftedCoeffs_eq_fractionalLiftedCoeffs
    (hprofile_half :
      lifting_profile weights 22 cover (fun _ : Fin 7 ↦ (1 : ℝ)) 3 6 =
        1 / 2) :
    lifted_coefficients cover (fun _ : Fin 7 ↦ (1 : ℝ)) weights
      (lifting_profile weights 22 cover (fun _ : Fin 7 ↦ (1 : ℝ)) 3) =
      fractionalLiftedCoeffs := by
  funext j
  unfold fractionalLiftedCoeffs
  by_cases hj : j ∈ cover
  · rw [lifted_coefficients_apply_of_mem hj, lifted_cover_inequality_coeff_of_mem hj]
  · rw [lifted_coefficients_apply_of_not_mem hj, lifted_cover_inequality_coeff_of_not_mem hj,
      weight_eq_six_of_not_mem_cover hj, hprofile_half]
    fin_cases j <;> simp [cover] at hj ⊢

/-- If the all-ones base inequality is valid, the profile is superadditive on `[0,22]`,
and its value at six is one half, then `fractionalLiftedCoeffs` is the unique
pointwise maximal lifting at right-hand side three. -/
theorem fractionalLiftedCoeffs_isUniqueMaximal_of_baseCoeffs
    (hbase : is_valid_inequality (zero_one_knapsack_set weights 22)
      (base_coefficients cover (fun _ : Fin 7 ↦ (1 : ℝ))) (3 : ℝ))
    (hf_super : is_superadditive_on_Icc
      (lifting_profile weights 22 cover (fun _ : Fin 7 ↦ (1 : ℝ)) 3) (22 : ℝ))
    (hprofile_half :
      lifting_profile weights 22 cover (fun _ : Fin 7 ↦ (1 : ℝ)) 3 6 =
        1 / 2) :
    is_unique_maximal_lifting_of_base_inequality (zero_one_knapsack_set weights 22)
      cover (fun _ : Fin 7 ↦ (1 : ℝ)) (3 : ℝ) fractionalLiftedCoeffs := by
  have hcover_nonneg : ∀ ⦃j : Fin 7⦄, j ∈ cover → 0 ≤ weights j := by
    intro j hj
    exact weight_nonneg_of_mem_cover hj
  have hweights : ∀ ⦃j : Fin 7⦄, j ∉ cover →
      weights j ∈ Set.Icc (0 : ℝ) (22 : ℝ) := by
    intro j hj
    exact weight_mem_Icc_of_not_mem_cover hj
  simpa [profileLiftedCoeffs_eq_fractionalLiftedCoeffs hprofile_half] using
    lifting_profile_is_unique_maximal_lifting
      weights (22 : ℝ) cover (fun _ : Fin 7 ↦ (1 : ℝ)) (3 : ℝ)
      hbase hcover_nonneg hweights hf_super

/-- If the cover inequality with zero coefficients outside the cover is valid, the profile is
superadditive on `[0,22]`, and its value at six is one half, then `fractionalLiftedCoeffs`
is the unique pointwise maximal lifting at right-hand side three. -/
theorem fractionalLiftedCoeffs_isUniqueMaximal
    (hbase : is_valid_inequality (zero_one_knapsack_set weights 22)
      (lifted_cover_inequality_coeff cover 0) (3 : ℝ))
    (hf_super : is_superadditive_on_Icc
      (lifting_profile weights 22 cover (fun _ : Fin 7 ↦ (1 : ℝ)) 3) (22 : ℝ))
    (hprofile_half :
      lifting_profile weights 22 cover (fun _ : Fin 7 ↦ (1 : ℝ)) 3 6 =
        1 / 2) :
    is_unique_maximal_lifting_of_base_inequality (zero_one_knapsack_set weights 22)
      cover (fun _ : Fin 7 ↦ (1 : ℝ)) (3 : ℝ) fractionalLiftedCoeffs := by
  have hbase' : is_valid_inequality (zero_one_knapsack_set weights 22)
      (base_coefficients cover (fun _ : Fin 7 ↦ (1 : ℝ))) (3 : ℝ) := by
    simpa [baseCoeffsOnes_eq_liftedCoverZero] using hbase
  exact
    fractionalLiftedCoeffs_isUniqueMaximal_of_baseCoeffs hbase' hf_super hprofile_half

end Knapsack22

end
