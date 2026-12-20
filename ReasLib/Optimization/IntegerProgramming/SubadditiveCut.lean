/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Sublinear.IntegerScaling
public import ReasLib.LinearAlgebra.Matrix.MulVec
public import ReasLib.Optimization.IntegerProgramming.SplitClosure

/-!
# Subadditive cuts for integer covering systems

Let `g` be a monotone subadditive function with `g 0 = 0`. Applying `g` to each
column of a covering system `A x ≥ b` gives coefficients for a valid linear
inequality with lower bound `g b`. The inequality holds on the nonnegative
integer solutions and on their real convex hull.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

open scoped BigOperators Matrix

public section

namespace ReasLib.Optimization.IntegerProgramming

variable {m n : ℕ}

/-- The nonnegative integer solutions of the covering system `A x ≥ b`, expressed
by imposing integrality on every coordinate in `(-A) x ≤ -b` and intersecting
with the nonnegative orthant. -/
@[expose] def nonnegIntegerCoveringSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  mixed_integer_feasible_set (-A) (-b) Finset.univ ∩ Set.Ici (0 : Fin n → ℝ)

/-- A vector belongs to the nonnegative integer covering set exactly when it satisfies
`A x ≥ b`, is nonnegative, and has integer coordinates. -/
theorem mem_nonnegIntegerCoveringSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ nonnegIntegerCoveringSet A b ↔
      b ≤ A *ᵥ x ∧ 0 ≤ x ∧ ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℝ) := by
  rw [nonnegIntegerCoveringSet, Set.mem_inter_iff, mem_mixed_integer_feasible_set_iff]
  constructor
  · rintro ⟨hx, hx_nonneg⟩
    refine ⟨?_, hx_nonneg, ?_⟩
    · intro i
      have hi : ((-A) *ᵥ x) i ≤ (-b) i := hx.1 i
      have hi' : -((A *ᵥ x) i) ≤ -(b i) := by
        simpa [Matrix.neg_mulVec] using hi
      simpa using neg_le_neg hi'
    · intro j
      simpa using hx.2 j (by simp)
  · rintro ⟨hAx, hx_nonneg, hx_int⟩
    refine ⟨?_, hx_nonneg⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hi : -((A *ᵥ x) i) ≤ -(b i) := neg_le_neg (hAx i)
      simpa [Matrix.neg_mulVec] using hi
    · intro j _
      exact hx_int j

/-- If `g` is monotone and subadditive with `g 0 = 0`, the cut with coefficients
`-g (A.col j)` and upper bound `-g b` is valid on the nonnegative integer
solutions of `A x ≥ b`. -/
theorem subadditiveCut_validOn_coveringSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (g : (Fin m → ℝ) → ℝ)
    (hg_mono : Monotone g)
    (hg_subadditive : g.Subadditive)
    (hg_zero : g 0 = 0) :
    is_valid_inequality
      (nonnegIntegerCoveringSet A b)
      (fun j ↦ -g (A.col j))
      (-g b) := by
  apply (valid_ge_inequality_iff_is_valid_inequality_neg
    (α := fun j ↦ g (A.col j))).mp
  intro y hy
  rw [mem_nonnegIntegerCoveringSet_iff] at hy
  rcases hy with ⟨hAy, hy_nonneg, hy_int⟩
  have hg_zero_le : g 0 ≤ 0 := le_of_eq hg_zero
  have hcolumn_bound :
      ∀ j : Fin n, g (y j • A.col j) ≤ g (A.col j) * y j := by
    intro j
    -- Each coefficient is a nonnegative integer, so the one-column term is controlled by the
    -- integer-smul bound.
    have hterm :=
      Function.Subadditive.le_nonneg_integral_smul g hg_zero hg_subadditive
        (r := A.col j)
        (t := y j)
        (ht_nonneg := hy_nonneg j)
        (ht_int := hy_int j)
    simpa [mul_comm] using hterm
  have hsum_bound :
      ∑ j : Fin n, g (y j • A.col j) ≤ ∑ j : Fin n, g (A.col j) * y j := by
    -- Sum the coordinatewise one-column bounds.
    exact Finset.sum_le_sum (fun j _ ↦ hcolumn_bound j)
  have hcut :
      g b ≤ ∑ j : Fin n, g (A.col j) * y j := by
    -- Normalize `A *ᵥ y` to a column sum, apply monotonicity, then use subadditivity and the
    -- coordinatewise integral-scaling bound.
    calc
      g b ≤ g (A *ᵥ y) := hg_mono hAy
      _ = g (∑ j : Fin n, y j • A.col j) := by
        rw [Matrix.mulVec_eq_sum_smul_cols]
      _ ≤ ∑ j : Fin n, g (y j • A.col j) := by
        simpa using
          (Finset.le_sum_of_subadditive
            g
            hg_zero_le
            hg_subadditive
            Finset.univ
            (fun j : Fin n ↦ y j • A.col j))
      _ ≤ ∑ j : Fin n, g (A.col j) * y j := hsum_bound
  simpa only [dotProduct] using hcut

/-- Let `g : ℝ^m → ℝ` be monotone and subadditive with `g 0 = 0`. On the real
convex hull of the nonnegative integer solutions of `A x ≥ b`, the inequality
`g b ≤ ∑ j, g (A.col j) * x j` holds. -/
theorem subadditiveCut_le_sum_on_convexHull
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (g : (Fin m → ℝ) → ℝ)
    (hg_mono : Monotone g)
    (hg_subadditive : g.Subadditive)
    (hg_zero : g 0 = 0)
    (x : Fin n → ℝ)
    (hx : x ∈ convexHull ℝ (nonnegIntegerCoveringSet A b)) :
    g b ≤ ∑ j : Fin n, g (A.col j) * x j := by
  -- Transfer validity from the integer feasible set to its real convex hull.
  have hvalid :
      is_valid_inequality
        (convexHull ℝ (nonnegIntegerCoveringSet A b))
        (fun j ↦ -g (A.col j))
        (-g b) :=
    is_valid_inequality_convexHull_iff.mpr
      (subadditiveCut_validOn_coveringSet A b g hg_mono hg_subadditive hg_zero)
  -- Recover the lower bound by negating both sides.
  simpa only [dotProduct] using
    (valid_ge_inequality_iff_is_valid_inequality_neg
      (α := fun j ↦ g (A.col j))).mpr hvalid hx

/-- If `g` is monotone and subadditive with `g 0 = 0`, the cut with coefficients
`-g (A.col j)` and upper bound `-g b` is valid on the real convex hull of the
nonnegative integer solutions of `A x ≥ b`. -/
theorem subadditiveCut_validOn_convexHull
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (g : (Fin m → ℝ) → ℝ)
    (hg_mono : Monotone g)
    (hg_subadditive : g.Subadditive)
    (hg_zero : g 0 = 0) :
    is_valid_inequality
      (convexHull ℝ (nonnegIntegerCoveringSet A b))
      (fun j ↦ -g (A.col j))
      (-g b) := by
  exact is_valid_inequality_convexHull_iff.mpr
    (subadditiveCut_validOn_coveringSet A b g hg_mono hg_subadditive hg_zero)

end ReasLib.Optimization.IntegerProgramming
