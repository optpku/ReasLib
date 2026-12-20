/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver
public import ReasLib.Optimization.LinearProgramming.Homogenization
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Semidefinite Lovász–Schrijver relaxations of linear systems

For a feasible region given by a real matrix inequality, the semidefinite
Lovász–Schrijver relaxation has an equivalent presentation by normalized
matrix witnesses. The successor columns and their complements satisfy the
original inequalities with the right-hand side scaled by their heights.
Positive semidefiniteness forces the relevant column to vanish when its
height is zero.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

open scoped Matrix LovaszSchrijverNotation

public section

variable {m n : ℕ}

namespace LovaszSchrijver

/-- For a symmetric positive semidefinite lift whose diagonal agrees with its first column at
successor indices, a zero lifted weight forces the corresponding column to vanish. -/
lemma liftedColumn_eq_zero_of_zeroWeight
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hYpsd : Y.PosSemidef)
    (hYsymm : Yᵀ = Y)
    (hdiag : ∀ i : Fin n, Y i.succ i.succ = Y i.succ 0)
    (i : Fin n)
    (hzero : Y 0 i.succ = 0) :
    Y *ᵥ Pi.single i.succ 1 = 0 := by
  have hsymmEntry : Y i.succ 0 = Y 0 i.succ := by
    simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hYsymm 0) i.succ
  apply (hYpsd.dotProduct_mulVec_zero_iff (x := Pi.single i.succ 1)).mp
  rw [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul]
  rw [Matrix.col_apply, hdiag i, hsymmEntry, hzero]

/-- For a symmetric positive semidefinite lift with unit height and the first-column diagonal
relation, a unit lifted weight forces the first column and the corresponding column to agree. -/
lemma differenceColumn_eq_zero_of_unitWeight
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hYpsd : Y.PosSemidef)
    (hYsymm : Yᵀ = Y)
    (hY00 : Y 0 0 = 1)
    (hdiag : ∀ i : Fin n, Y i.succ i.succ = Y i.succ 0)
    (i : Fin n)
    (hunit : Y 0 i.succ = 1) :
    Y *ᵥ (Pi.single 0 1 - Pi.single i.succ 1) = 0 := by
  have hsymmEntry : Y i.succ 0 = Y 0 i.succ := by
    simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hYsymm 0) i.succ
  have hdiagOne : Y i.succ i.succ = 1 := by
    rw [hdiag i, hsymmEntry, hunit]
  apply (hYpsd.dotProduct_mulVec_zero_iff (x := Pi.single 0 1 - Pi.single i.succ 1)).mp
  rw [star_trivial, Matrix.mulVec_sub, sub_dotProduct]
  simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Pi.sub_apply, Matrix.col_apply,
    hY00, hsymmEntry, hunit, hdiagOne, sub_self]

end LovaszSchrijver

namespace IsLovaszSchrijverMatrix

/-- A symmetric positive semidefinite lift with unit height, feasible first column of the form
`(1, x)`, the first-column diagonal relation, and the scaled column and complementary column
inequalities satisfies the Lovász–Schrijver matrix conditions for the feasible region. -/
theorem of_primal_feasible_region_normalized_linear_conditions
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {x : Fin n → ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hYsymm : Yᵀ = Y)
    (hY00 : Y 0 0 = 1)
    (hcol0 : A *ᵥ (fun j : Fin n ↦ Y j.succ 0) ≤ b)
    (hcols : ∀ i : Fin n,
      0 ≤ Y 0 i.succ ∧
        A *ᵥ (fun j : Fin n ↦ Y j.succ i.succ) ≤ (Y 0 i.succ) • b ∧
          0 ≤ 1 - Y 0 i.succ ∧
            A *ᵥ (fun j : Fin n ↦ Y j.succ 0 - Y j.succ i.succ) ≤
              (1 - Y 0 i.succ) • b)
    (hdiag : ∀ i : Fin n, Y i.succ i.succ = Y i.succ 0)
    (hYpsd : Y.PosSemidef)
    (hfirst : Y *ᵥ Pi.single 0 1 = homogenized_point x) :
    IsLovaszSchrijverMatrix (primal_feasible_region A b) Y := by
  have hxPoly : x ∈ primal_feasible_region A b := by
    -- Read the tail of the first column as `x` and transfer the normalized inequalities.
    rw [mem_primal_feasible_region_iff]
    have htail : (fun j : Fin n ↦ Y j.succ 0) = x := by
      funext j
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point] using congr_fun hfirst j.succ
    intro i
    simpa [htail] using hcol0 i
  have hxHull : x ∈ convexHull ℝ (primal_feasible_region A b) := by
    rw [convexHull_eq_self.2 (convex_primal_feasible_region A b)]
    exact hxPoly
  rw [isLovaszSchrijverMatrix_iff]
  refine ⟨hYsymm, ?_, ?_, hdiag⟩
  · -- The first column is exactly the homogenized feasible point `(1, x)`.
    simpa [hfirst] using
      homogenized_point_mem_homogenized_cone (primal_feasible_region A b) hxHull
  · intro i
    rcases hcols i with ⟨hweight_nonneg, hcolIneq, hcomp_nonneg, hcompIneq⟩
    refine ⟨?_, ?_⟩
    · by_cases hzero : Y 0 i.succ = 0
      · -- Zero lifted weight collapses the whole lifted column by positive semidefiniteness.
        rw [LovaszSchrijver.liftedColumn_eq_zero_of_zeroWeight hYpsd hYsymm hdiag i hzero]
        simpa using
          homogenizedCone_nonneg_smul_mem (primal_feasible_region A b) (a := 0)
            (homogenized_point_mem_homogenized_cone (primal_feasible_region A b) hxHull) le_rfl
      · -- Positive lifted weight lets us dehomogenize directly.
        have hpos : 0 < Y 0 i.succ := lt_of_le_of_ne hweight_nonneg (Ne.symm hzero)
        have hcolVec :
            Y *ᵥ Pi.single i.succ 1 =
              Fin.cons (Y 0 i.succ) (fun j : Fin n ↦ Y j.succ i.succ) := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [Matrix.col_apply]
          · intro j
            simp [Matrix.col_apply]
        rw [hcolVec]
        exact primal_feasible_region.cons_mem_homogenizedCone_of_pos hpos hcolIneq
    · by_cases hunitZero : 1 - Y 0 i.succ = 0
      · -- Zero complementary weight collapses the complementary column by PSD.
        have hunit : Y 0 i.succ = 1 := by linarith
        rw [LovaszSchrijver.differenceColumn_eq_zero_of_unitWeight hYpsd hYsymm hY00 hdiag i hunit]
        simpa using
          homogenizedCone_nonneg_smul_mem (primal_feasible_region A b) (a := 0)
            (homogenized_point_mem_homogenized_cone (primal_feasible_region A b) hxHull) le_rfl
      · -- Positive complementary weight also dehomogenizes directly.
        have hpos : 0 < 1 - Y 0 i.succ := lt_of_le_of_ne hcomp_nonneg (Ne.symm hunitZero)
        have hcompVec :
            Y *ᵥ (Pi.single 0 1 - Pi.single i.succ 1) =
              Fin.cons (1 - Y 0 i.succ) (fun j : Fin n ↦ Y j.succ 0 - Y j.succ i.succ) := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply] using hY00
          · intro j
            simp [Matrix.mulVec_sub, Matrix.col_apply]
        rw [hcompVec]
        exact primal_feasible_region.cons_mem_homogenizedCone_of_pos hpos hcompIneq

/-- Lovász–Schrijver admissibility over a matrix feasible region gives symmetry, the diagonal
relation, and scaled linear bounds for the first column, successor columns, and complementary
columns at their nonnegative heights. At height zero, the cone condition also forces the column
to vanish. -/
theorem primal_feasible_region_linear_conditions
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : IsLovaszSchrijverMatrix (primal_feasible_region A b) Y) :
      Yᵀ = Y ∧
        0 ≤ Y 0 0 ∧
        A *ᵥ (fun j : Fin n ↦ Y j.succ 0) ≤ (Y 0 0) • b ∧
        (∀ i : Fin n,
          0 ≤ Y 0 i.succ ∧
            A *ᵥ (fun j : Fin n ↦ Y j.succ i.succ) ≤ (Y 0 i.succ) • b ∧
              0 ≤ Y 0 0 - Y 0 i.succ ∧
                A *ᵥ (fun j : Fin n ↦ Y j.succ 0 - Y j.succ i.succ) ≤
                  (Y 0 0 - Y 0 i.succ) • b) ∧
        (∀ i : Fin n, Y i.succ i.succ = Y i.succ 0) := by
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hYsymm, hcol0Cone, hcolsCone, hdiag⟩
  have hcol0Data := primal_feasible_region.scaled_inequalities_of_mem_homogenizedCone hcol0Cone
  refine ⟨hYsymm, ?_, ?_, ?_, hdiag⟩
  · simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hcol0Data.1
  · simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hcol0Data.2
  · intro i
    rcases hcolsCone i with ⟨hcolCone, hcompCone⟩
    have hcolData := primal_feasible_region.scaled_inequalities_of_mem_homogenizedCone hcolCone
    have hcompData := primal_feasible_region.scaled_inequalities_of_mem_homogenizedCone hcompCone
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hcolData.1
    · simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hcolData.2
    · simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply] using hcompData.1
    · simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply] using hcompData.2

end IsLovaszSchrijverMatrix

namespace LovaszSchrijver

/-- The normalized semidefinite Lovász–Schrijver presentation of a real matrix system. A point
`x` has a symmetric positive semidefinite witness with unit height, first column `(1, x)`
with `x` feasible in the base system, the first-column diagonal relation, and scaled
inequalities at nonnegative heights for every successor column and its complement. -/
@[expose] def polyhedralNPlus
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Yᵀ = Y ∧
        Y 0 0 = 1 ∧
        A *ᵥ (fun j : Fin n ↦ Y j.succ 0) ≤ b ∧
        (∀ i : Fin n,
          0 ≤ Y 0 i.succ ∧
            A *ᵥ (fun j : Fin n ↦ Y j.succ i.succ) ≤ (Y 0 i.succ) • b ∧
              0 ≤ 1 - Y 0 i.succ ∧
                A *ᵥ (fun j : Fin n ↦ Y j.succ 0 - Y j.succ i.succ) ≤
                  (1 - Y 0 i.succ) • b) ∧
        (∀ i : Fin n, Y i.succ i.succ = Y i.succ 0) ∧
        Y.PosSemidef ∧
        Y *ᵥ Pi.single 0 1 = homogenized_point x}

/-- Membership in the normalized polyhedral lift is equivalent to a symmetric positive
semidefinite witness with first column `(1, x)`, unit height, the first-column diagonal
relation, and the displayed first-column, successor-column, and complementary-column bounds. -/
theorem mem_polyhedralNPlus_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ polyhedralNPlus A b ↔
      ∃ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        Yᵀ = Y ∧
          Y 0 0 = 1 ∧
          A *ᵥ (fun j : Fin n ↦ Y j.succ 0) ≤ b ∧
          (∀ i : Fin n,
            0 ≤ Y 0 i.succ ∧
              A *ᵥ (fun j : Fin n ↦ Y j.succ i.succ) ≤ (Y 0 i.succ) • b ∧
                0 ≤ 1 - Y 0 i.succ ∧
                  A *ᵥ (fun j : Fin n ↦ Y j.succ 0 - Y j.succ i.succ) ≤
                    (1 - Y 0 i.succ) • b) ∧
          (∀ i : Fin n, Y i.succ i.succ = Y i.succ 0) ∧
          Y.PosSemidef ∧
          Y *ᵥ Pi.single 0 1 = homogenized_point x :=
  Iff.rfl

/-- For every finite real matrix system, the normalized scaled-inequality presentation agrees
with the semidefinite Lovász–Schrijver relaxation of the feasible region. -/
theorem polyhedralNPlus_eq_NPlus
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    polyhedralNPlus A b = N₊(primal_feasible_region A b) := by
  ext x
  constructor
  · intro hx
    rw [mem_polyhedralNPlus_iff] at hx
    rw [mem_lovasz_schrijver_N_plus_iff]
    rcases hx with ⟨Y, hYsymm, hY00, hcol0, hcols, hdiag, hYpsd, hfirst⟩
    -- Reuse the normalized witness directly after rebuilding the canonical owner conditions.
    refine ⟨Y, ?_, hYpsd, hfirst⟩
    exact IsLovaszSchrijverMatrix.of_primal_feasible_region_normalized_linear_conditions
      hYsymm hY00 hcol0 hcols hdiag hYpsd hfirst
  · intro hx
    rw [mem_lovasz_schrijver_N_plus_iff] at hx
    rw [mem_polyhedralNPlus_iff]
    rcases hx with ⟨Y, hY, hYpsd, hfirst⟩
    have hlinear := hY.primal_feasible_region_linear_conditions
    rcases hlinear with ⟨hYsymm, hY00_nonneg, hcol0, hcols, hdiag⟩
    have hY00 : Y 0 0 = 1 := by
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point] using congr_fun hfirst 0
    -- Unit height specializes the scaled bounds to the normalized matrix system.
    refine ⟨Y, hYsymm, hY00, ?_, ?_, hdiag, hYpsd, hfirst⟩
    · simpa [hY00] using hcol0
    · intro i
      rcases hcols i with ⟨hweight_nonneg, hcolIneq, hcomp_nonneg, hcompIneq⟩
      refine ⟨hweight_nonneg, hcolIneq, ?_, ?_⟩
      · simpa [hY00] using hcomp_nonneg
      · simpa [hY00] using hcompIneq

end LovaszSchrijver
