/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A triangle fixed by mixed-integer Chvátal closure

The triangle with vertices `(0, 0)`, `(1, 0)`, and `(1 / 2, 1)` is considered
with integrality imposed on the first coordinate only. Its mixed-integer
points lie on the horizontal axis, so their convex hull excludes the
fractional vertex. Every admissible Chvátal multiplier yields a cut valid
on the entire triangle, so one closure step leaves the triangle unchanged.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 5.
-/

public section

namespace ReasLib.Optimization.IntegerProgramming.ChvatalTriangle

open LinearEquiv
open scoped Matrix

/-- The ordered coefficient rows for
`-2 x + y ≤ 0`, `2 x + y ≤ 2`, and `-y ≤ 0`. -/
@[expose] def matrix : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![-(2 : ℝ), 1], ![2, 1], ![0, -(1 : ℝ)]]

/-- The right-hand sides of the three triangle inequalities in row order. -/
@[expose] def rhs : Fin 3 → ℝ :=
  ![0, 2, 0]

/-- The singleton coordinate index set imposing integrality on the first coordinate `x`. -/
@[expose] def integerIndices : Finset (Fin 2) :=
  {0}

/-- The triangle `P = {(x, y) ∈ ℝ² | y ≤ 2 x, 2 x + y ≤ 2, 0 ≤ y}`,
obtained by pulling back the primal feasible region along the pair-to-vector equivalence. -/
@[expose] def polyhedron : Set (ℝ × ℝ) :=
  (finTwoArrow ℝ ℝ).symm ⁻¹' primal_feasible_region matrix rhs

/-- A pair lies in the triangle exactly when its coordinates satisfy the three defining inequalities. -/
theorem mem_polyhedron_iff
    {xy : ℝ × ℝ} :
    xy ∈ polyhedron ↔
      xy.2 ≤ 2 * xy.1 ∧ 2 * xy.1 + xy.2 ≤ 2 ∧ 0 ≤ xy.2 := by
  rw [polyhedron, Set.mem_preimage, mem_primal_feasible_region_iff]
  constructor
  · intro hxy
    -- Read the three row inequalities in the concrete `(x, y)` coordinates.
    have h0 : -2 * xy.1 + xy.2 ≤ 0 := by
      simpa [matrix, rhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, LinearEquiv.finTwoArrow] using hxy 0
    have h1 : 2 * xy.1 + xy.2 ≤ 2 := by
      simpa [matrix, rhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, LinearEquiv.finTwoArrow] using hxy 1
    have h2 : -xy.2 ≤ 0 := by
      simpa [matrix, rhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, LinearEquiv.finTwoArrow] using hxy 2
    refine ⟨?_, h1, ?_⟩
    · linarith
    · linarith
  · rintro ⟨hy_le, hsum_le, hy_nonneg⟩ i
    -- Reassemble the owner-side matrix inequality row by row.
    fin_cases i
    · have h0 : -2 * xy.1 + xy.2 ≤ 0 := by
        linarith
      simpa [matrix, rhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, LinearEquiv.finTwoArrow] using h0
    · simpa [matrix, rhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, LinearEquiv.finTwoArrow] using hsum_le
    · have h2 : -xy.2 ≤ 0 := by
        linarith
      simpa [matrix, rhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, LinearEquiv.finTwoArrow] using h2

/-- The mixed-integer set `P ∩ (ℤ × ℝ)` obtained by pulling back matrix feasibility with
integrality on the first coordinate. -/
@[expose] def mixedIntegerSet : Set (ℝ × ℝ) :=
  (finTwoArrow ℝ ℝ).symm ⁻¹'
    mixed_integer_feasible_set
      matrix
      rhs
      integerIndices

/-- A pair is mixed-integer feasible exactly when it lies in the triangle and its first
coordinate is an integer. -/
theorem mem_mixedIntegerSet_iff
    {xy : ℝ × ℝ} :
    xy ∈ mixedIntegerSet ↔
      xy ∈ polyhedron ∧ ∃ z : ℤ, xy.1 = (z : ℝ) := by
  rw [mixedIntegerSet, Set.mem_preimage, mem_mixed_integer_feasible_set_iff]
  constructor
  · rintro ⟨hxy, hint⟩
    refine ⟨?_, ?_⟩
    · -- The owner-side feasibility condition is exactly pair-model membership in `P`.
      change (finTwoArrow ℝ ℝ).symm xy ∈
        primal_feasible_region matrix rhs
      exact (mem_primal_feasible_region_iff matrix rhs _).2 hxy
    · simpa [LinearEquiv.finTwoArrow] using
        hint 0 (by simp [integerIndices])
  · rintro ⟨hxy, ⟨z, hz⟩⟩
    refine ⟨?_, ?_⟩
    · -- Repackage pair-model feasibility into the owner-side inequality data.
      have hxy' : (finTwoArrow ℝ ℝ).symm xy ∈
          primal_feasible_region matrix rhs := by
        simpa [polyhedron] using hxy
      exact (mem_primal_feasible_region_iff matrix rhs _).1 hxy'
    · intro j hj
      fin_cases j
      · simpa [LinearEquiv.finTwoArrow, integerIndices] using ⟨z, hz⟩
      · simp [integerIndices] at hj

/-- The fractional vertex `(1 / 2, 1)` of the triangle. -/
@[expose] noncomputable def fractionalVertex : ℝ × ℝ :=
  ((1 : ℝ) / 2, (1 : ℝ))

/-- The fractional point `(1 / 2, 1)` satisfies the triangle inequalities. -/
theorem fractionalVertex_mem_polyhedron :
    fractionalVertex ∈ polyhedron := by
  -- Check the three defining inequalities directly at the displayed vertex.
  rw [fractionalVertex, mem_polyhedron_iff]
  norm_num

/-- The mixed-integer Chvátal closure of the triangle in pair coordinates, obtained by pulling
back the matrix-based closure along the pair-to-vector equivalence. -/
@[expose] def closure : Set (ℝ × ℝ) :=
  (finTwoArrow ℝ ℝ).symm ⁻¹'
    chvatalClosure
      matrix
      rhs
      integerIndices

/-- A pair belongs to the closure exactly when its coordinate vector belongs to the matrix-based
mixed-integer Chvátal closure. -/
theorem mem_closure_iff
    {xy : ℝ × ℝ} :
    xy ∈ closure ↔
      (finTwoArrow ℝ ℝ).symm xy ∈
        chvatalClosure
          matrix
          rhs
          integerIndices :=
  Iff.rfl

/-- The first coordinate of every point in the triangle belongs to `[0, 1]`. -/
lemma fst_bounds_of_mem_polyhedron
    {xy : ℝ × ℝ}
    (hxy : xy ∈ polyhedron) :
    0 ≤ xy.1 ∧ xy.1 ≤ 1 := by
  -- Combine `y ≤ 2x`, `2x + y ≤ 2`, and `0 ≤ y` to trap the first coordinate.
  rcases (mem_polyhedron_iff.mp hxy) with ⟨hy_le, hsum_le, hy_nonneg⟩
  constructor <;> linarith

/-- Every mixed-integer feasible point of the triangle lies on the axis `y = 0`. -/
lemma snd_eq_zero_of_mem_mixedIntegerSet
    {xy : ℝ × ℝ}
    (hxy : xy ∈ mixedIntegerSet) :
    xy.2 = 0 := by
  -- The integral first coordinate lies in `[0, 1]`, so only the cases `x = 0` and `x = 1`
  -- remain, and both force `y = 0` from the defining inequalities of `P`.
  rcases (mem_mixedIntegerSet_iff.mp hxy) with ⟨hpoly, ⟨z, hz⟩⟩
  have hx_bounds := fst_bounds_of_mem_polyhedron hpoly
  have hz_nonneg_real : 0 ≤ (z : ℝ) := by
    simpa [hz] using hx_bounds.1
  have hz_le_one_real : (z : ℝ) ≤ 1 := by
    simpa [hz] using hx_bounds.2
  have hz_nonneg : 0 ≤ z := by
    exact_mod_cast hz_nonneg_real
  have hz_le_one : z ≤ 1 := by
    exact_mod_cast hz_le_one_real
  rcases (mem_polyhedron_iff.mp hpoly) with ⟨hy_le, hsum_le, hy_nonneg⟩
  interval_cases z
  · have hx_zero : xy.1 = 0 := by
      simpa using hz
    have hy_nonpos : xy.2 ≤ 0 := by
      linarith
    linarith
  · have hx_one : xy.1 = 1 := by
      simpa using hz
    have hy_nonpos : xy.2 ≤ 0 := by
      linarith
    linarith

/-- The convex hull of the triangle's mixed-integer feasible set is contained in the axis
`y = 0`. -/
lemma convexHull_mixedIntegerSet_subset_axis :
    convexHull ℝ mixedIntegerSet ⊆
      {xy : ℝ × ℝ | xy.2 = 0} := by
  -- Every generator lies on the axis, and that axis is convex.
  have hsubset : mixedIntegerSet ⊆ {xy : ℝ × ℝ | xy.2 = 0} := by
    intro xy hxy
    exact snd_eq_zero_of_mem_mixedIntegerSet hxy
  have haxis_convex : Convex ℝ {xy : ℝ × ℝ | xy.2 = 0} := by
    intro x hx y hy a b ha hb hab
    have hx0 : x.2 = 0 := hx
    have hy0 : y.2 = 0 := hy
    change (a • x + b • y).2 = 0
    simp [hx0, hy0]
  intro xy hxy
  exact convexHull_min hsubset haxis_convex hxy

/-- For a nonnegative row multiplier `u` with integral first aggregate coefficient, that
coefficient is at most the floored aggregate right-hand side. The rounded inequality
therefore holds at the endpoint `(1, 0)` regardless of the second coefficient. -/
lemma fstCoeff_le_floor_rhs
    {u : Fin 3 → ℝ}
    (hu_nonneg : ∀ i : Fin 3, 0 ≤ u i)
    (hu_int : ∃ z : ℤ, (u ᵥ* matrix) 0 = (z : ℝ)) :
    (u ᵥ* matrix) 0 ≤
      (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := by
  rcases hu_int with ⟨z, hz⟩
  have hxcoeff_le : (u ᵥ* matrix) 0 ≤ 2 * u 1 := by
    -- Expand the `x`-coefficient and discard the nonpositive contribution `-2 * u 0`.
    have hcoeff : (u ᵥ* matrix) 0 = -2 * u 0 + 2 * u 1 := by
      calc
        (u ᵥ* matrix) 0 = -(u 0 * 2) + u 1 * 2 := by
          simp [matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        _ = -2 * u 0 + 2 * u 1 := by
          ring
    rw [hcoeff]
    nlinarith [hu_nonneg 0]
  have hz_le_floor_rhs_int : z ≤ ⌊u ⬝ᵥ rhs⌋ := by
    -- The coefficient is integral, so it suffices to compare it with the unfloored right-hand
    -- side and then invoke `Int.le_floor`.
    apply Int.le_floor.mpr
    calc
      (z : ℝ) = (u ᵥ* matrix) 0 := by
        rw [hz]
      _ ≤ 2 * u 1 := hxcoeff_le
      _ = u ⬝ᵥ rhs := by
        calc
          2 * u 1 = u 1 * 2 := by
            ring
          _ = u ⬝ᵥ rhs := by
            simp [rhs, dotProduct, Fin.sum_univ_three]
  have hz_le_floor_rhs_real :
      (z : ℝ) ≤ (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := by
    exact_mod_cast hz_le_floor_rhs_int
  calc
    (u ᵥ* matrix) 0 = (z : ℝ) := hz
    _ ≤ (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := hz_le_floor_rhs_real

/-- The convex hull of the triangle's mixed-integer feasible set differs from the triangle. -/
theorem convexHull_mixedIntegerSet_ne_polyhedron :
    convexHull ℝ mixedIntegerSet ≠ polyhedron := by
  intro hEq
  -- The fractional vertex belongs to `P`, but the mixed-integer hull stays on the axis `y = 0`.
  have hvertex_hull :
      fractionalVertex ∈ convexHull ℝ mixedIntegerSet := by
    rw [hEq]
    exact fractionalVertex_mem_polyhedron
  have haxis : fractionalVertex.2 = 0 :=
    convexHull_mixedIntegerSet_subset_axis hvertex_hull
  norm_num [fractionalVertex] at haxis

/-- The mixed-integer Chvátal closure of the triangle equals the triangle. -/
theorem closure_eq_polyhedron :
    closure = polyhedron := by
  ext xy
  constructor
  · intro hxy
    rw [mem_closure_iff] at hxy
    -- Every Chvátal closure sits inside the original polyhedron.
    have hpoly :
        (finTwoArrow ℝ ℝ).symm xy ∈
          primal_feasible_region matrix rhs :=
      chvatalClosure_subset_polyhedron
        matrix
        rhs
        integerIndices
        hxy
    simpa [polyhedron] using hpoly
  · intro hxy
    rw [mem_closure_iff, chvatalClosure.mem_expanded_iff]
    refine ⟨?_, ?_⟩
    · -- Start from the ambient polyhedron membership.
      simpa [polyhedron] using hxy
    · intro u hu_nonneg hu_int hu_zero
      -- The continuous-coordinate condition kills the `y` coefficient, leaving a one-dimensional
      -- cut in `x`.
      let a : ℝ := (u ᵥ* matrix) 0
      have hcontinuous : (u ᵥ* matrix) 1 = 0 := by
        exact hu_zero 1 (by simp [integerIndices])
      have hx_bounds := fst_bounds_of_mem_polyhedron hxy
      have ha_floor :
          a ≤ (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := by
        dsimp [a]
        exact fstCoeff_le_floor_rhs hu_nonneg
          (hu_int 0 (by simp [integerIndices]))
      have hdot :
          (u ᵥ* matrix) ⬝ᵥ (finTwoArrow ℝ ℝ).symm xy = a * xy.1 := by
        -- After the `y`-coefficient vanishes, the dot product keeps only the `x` term.
        dsimp [a]
        simp [dotProduct, Fin.sum_univ_two, hcontinuous]
      by_cases ha_nonneg : 0 ≤ a
      · have hax : a * xy.1 ≤ a := by
          nlinarith [ha_nonneg, hx_bounds.2]
        calc
          (u ᵥ* matrix) ⬝ᵥ (finTwoArrow ℝ ℝ).symm xy = a * xy.1 := hdot
          _ ≤ a := hax
          _ ≤ (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := ha_floor
      · have ha_nonpos : a ≤ 0 := le_of_not_ge ha_nonneg
        have hax : a * xy.1 ≤ 0 := by
          nlinarith [ha_nonpos, hx_bounds.1]
        have hfloor_nonneg : 0 ≤ (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := by
          -- The right-hand side is `2 * u₁`, so its floor is nonnegative.
          have hrhs_nonneg : 0 ≤ u ⬝ᵥ rhs := by
            calc
              0 ≤ 2 * u 1 := by
                nlinarith [hu_nonneg 1]
              _ = u ⬝ᵥ rhs := by
                calc
                  2 * u 1 = u 1 * 2 := by
                    ring
                  _ = u ⬝ᵥ rhs := by
                    simp [rhs, dotProduct, Fin.sum_univ_three]
          exact_mod_cast Int.floor_nonneg.mpr hrhs_nonneg
        calc
          (u ᵥ* matrix) ⬝ᵥ (finTwoArrow ℝ ℝ).symm xy = a * xy.1 := hdot
          _ ≤ 0 := hax
          _ ≤ (((⌊u ⬝ᵥ rhs⌋ : ℤ) : ℝ)) := hfloor_nonneg

end ReasLib.Optimization.IntegerProgramming.ChvatalTriangle

end
