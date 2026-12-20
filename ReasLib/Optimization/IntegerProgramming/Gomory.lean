/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.Optimization.MixedInteger
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Tactic.Linarith

/-! Integer-programming validity results for Gomory fractional cuts. -/

open scoped BigOperators IntegerVectorNotation Matrix
open IsLocalization
public section
namespace ReasLib.Optimization.IntegerProgramming


universe u

/-- rewriting a tableau row into its fractional remainder
and its integral floor correction. -/
private lemma tableauFractionalRowSplit
    {ι : Type u}
    (N : Finset ι) (a x : ι → ℝ) (xB b : ℝ)
    (hrow : xB + (∑ j ∈ N, a j * x j) = b) :
    (∑ j ∈ N, Int.fract (a j) * x j) +
        (xB + ∑ j ∈ N, (((⌊a j⌋ : ℤ) : ℝ) * x j)) = b := by
  -- Rewrite each coefficient as floor plus fractional part and then regroup the row.
  calc
    (∑ j ∈ N, Int.fract (a j) * x j) + (xB + ∑ j ∈ N, (((⌊a j⌋ : ℤ) : ℝ) * x j))
        = xB + ((∑ j ∈ N, (((⌊a j⌋ : ℤ) : ℝ) * x j)) + (∑ j ∈ N, Int.fract (a j) * x j)) := by
            simp [add_left_comm, add_comm]
    _ = xB + ∑ j ∈ N, ((((⌊a j⌋ : ℤ) : ℝ) * x j) + Int.fract (a j) * x j) := by
          rw [← Finset.sum_add_distrib]
    _ = xB + ∑ j ∈ N, ((((⌊a j⌋ : ℤ) : ℝ) + Int.fract (a j)) * x j) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [add_mul]
    _ = xB + ∑ j ∈ N, a j * x j := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Int.floor_add_fract]
    _ = b := hrow

/-- the floor contribution of the tableau row is integral. -/
private lemma tableauFloorCorrection_isInteger
    {ι : Type u}
    (N : Finset ι) (a x : ι → ℝ) (xB : ℝ)
    (hx_integral : ∀ j ∈ N, IsInteger ℤ (x j))
    (hxB_integral : IsInteger ℤ xB) :
    IsInteger ℤ (xB + ∑ j ∈ N, (((⌊a j⌋ : ℤ) : ℝ) * x j)) := by
  -- Build the finite sum from integral summands and then add the integral basic variable.
  have hsum :
      IsInteger ℤ (∑ j ∈ N, (((⌊a j⌋ : ℤ) : ℝ) * x j)) := by
    classical
    revert hx_integral
    refine Finset.induction_on N ?_ ?_
    · intro hx_integral
      simpa using (IsLocalization.isInteger_zero : IsInteger ℤ (0 : ℝ))
    · intro j s hj hs hx_integral
      have hfloor : IsInteger ℤ ((((⌊a j⌋ : ℤ) : ℝ))) := by
        change ((((⌊a j⌋ : ℤ) : ℝ))) ∈ (algebraMap ℤ ℝ).rangeS
        exact RingHom.mem_rangeS_self (algebraMap ℤ ℝ) (⌊a j⌋)
      have hxj : IsInteger ℤ (x j) := hx_integral j (Finset.mem_insert_self j s)
      have hs_integral : IsInteger ℤ (∑ j ∈ s, (((⌊a j⌋ : ℤ) : ℝ) * x j)) := by
        refine hs ?_
        intro k hk
        exact hx_integral k (Finset.mem_insert_of_mem hk)
      have hmul : IsInteger ℤ ((((⌊a j⌋ : ℤ) : ℝ) * x j)) :=
        IsLocalization.isInteger_mul hfloor hxj
      simpa [Finset.sum_insert hj] using IsLocalization.isInteger_add hmul hs_integral
  -- Package the whole correction term as one integral quantity.
  exact IsLocalization.isInteger_add hxB_integral hsum

/-- the fractional-part remainder sum is nonnegative. -/
private lemma sumFractMul_nonneg
    {ι : Type u}
    (N : Finset ι) (a x : ι → ℝ)
    (hx_nonneg : ∀ j ∈ N, 0 ≤ x j) :
    0 ≤ ∑ j ∈ N, Int.fract (a j) * x j := by
  -- Each summand is a product of two nonnegative terms.
  classical
  revert hx_nonneg
  refine Finset.induction_on N ?_ ?_
  · intro hx_nonneg
    simp
  · intro j s hj hs hx_nonneg
    have hs_nonneg : 0 ≤ ∑ k ∈ s, Int.fract (a k) * x k := by
      refine hs ?_
      intro k hk
      exact hx_nonneg k (Finset.mem_insert_of_mem hk)
    have hj_nonneg : 0 ≤ x j := hx_nonneg j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj]
    exact add_nonneg
      (mul_nonneg (Int.fract_nonneg (a j)) hj_nonneg) hs_nonneg

/-- a nonnegative real dominates its fractional part. -/
private lemma fract_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Int.fract t ≤ t := by
  -- Compare `t` with `Int.fract t + ⌊t⌋`, using that the floor is nonnegative.
  have hfloor_nonneg : 0 ≤ (⌊t⌋ : ℤ) := Int.floor_nonneg.mpr ht
  have hfloor_nonneg_real : 0 ≤ (((⌊t⌋ : ℤ) : ℝ)) := by
    exact_mod_cast hfloor_nonneg
  calc
    Int.fract t ≤ Int.fract t + (((⌊t⌋ : ℤ) : ℝ)) := le_add_of_nonneg_right hfloor_nonneg_real
    _ = t := Int.fract_add_floor t

/-- Gomory fractional cut from a tableau row. If a tableau row
`xB + ∑ j ∈ N, a j * x j = b` has `IsInteger ℤ xB` and each `x j` on `N` is a
nonnegative integer, then `∑ j ∈ N, Int.fract (a j) * x j ≥ Int.fract b`.

The inequality remains valid when `b` is integral, since then `Int.fract b = 0`. -/
theorem gomoryFractionalCut_valid_of_tableauRow
    {ι : Type u}
    (N : Finset ι) (a x : ι → ℝ) (xB b : ℝ)
    (hrow : xB + (∑ j ∈ N, a j * x j) = b)
    (hx_nonneg : ∀ j ∈ N, 0 ≤ x j)
    (hx_integral : ∀ j ∈ N, IsInteger ℤ (x j))
    (hxB_integral : IsInteger ℤ xB) :
    ∑ j ∈ N, Int.fract (a j) * x j ≥ Int.fract b := by
  let s : ℝ := ∑ j ∈ N, Int.fract (a j) * x j
  let c : ℝ := xB + ∑ j ∈ N, (((⌊a j⌋ : ℤ) : ℝ) * x j)
  -- Split the tableau row into the nonnegative fractional remainder and an integral correction.
  have hsplit : s + c = b := by
    simpa [s, c] using tableauFractionalRowSplit N a x xB b hrow
  have hc_integral : IsInteger ℤ c := by
    simpa [c] using tableauFloorCorrection_isInteger N a x xB hx_integral hxB_integral
  rcases (show ∃ z : ℤ, (z : ℝ) = c by
    simpa [IsLocalization.IsInteger, RingHom.mem_rangeS] using hc_integral) with ⟨z, hz⟩
  -- Rewrite away the integral correction before comparing the remaining fractional sum with itself.
  have hfract_eq : Int.fract b = Int.fract s := by
    rw [← hz] at hsplit
    have hfract_row : Int.fract (s + (z : ℝ)) = Int.fract b := by
      exact congrArg Int.fract hsplit
    simpa using hfract_row.symm
  have hs_nonneg : 0 ≤ s := by
    simpa [s] using sumFractMul_nonneg N a x hx_nonneg
  -- The final inequality is `Int.fract s ≤ s`, transported along the row split.
  calc
    Int.fract b = Int.fract s := hfract_eq
    _ ≤ s := fract_le_self_of_nonneg hs_nonneg


/-- Rewriting the fixed tableau row isolates the Gomory-cut left-hand side as an affine expression. -/
theorem gomoryTableauRowCut_eq_rowRhs
    (x1 : ℤ) (x4 x5 : ℝ)
    (hrow : (x1 : ℝ) + (1 / 8 : ℝ) * x4 - (1 / 4 : ℝ) * x5 = (11 / 8 : ℝ)) :
    (1 / 8 : ℝ) * x4 + (3 / 4 : ℝ) * x5 = (11 / 8 : ℝ) - (x1 : ℝ) + x5 := by
  have hrow' : (1 / 8 : ℝ) * x4 - (1 / 4 : ℝ) * x5 = (11 / 8 : ℝ) - (x1 : ℝ) := by
    linarith
  calc
    (1 / 8 : ℝ) * x4 + (3 / 4 : ℝ) * x5 = (1 / 8 : ℝ) * x4 - (1 / 4 : ℝ) * x5 + x5 := by
      ring
    _ = (11 / 8 : ℝ) - (x1 : ℝ) + x5 := by rw [hrow']

/-- Under nonnegative slack variables and an integral basic variable, the fixed tableau row satisfies the Gomory cut lower bound. -/
theorem gomoryTableauRowCut_valid
    (x1 : ℤ) (x4 x5 : ℝ)
    (hx4_nonneg : 0 ≤ x4)
    (hx5_nonneg : 0 ≤ x5)
    (hrow : (x1 : ℝ) + (1 / 8 : ℝ) * x4 - (1 / 4 : ℝ) * x5 = (11 / 8 : ℝ)) :
    (1 / 8 : ℝ) * x4 + (3 / 4 : ℝ) * x5 ≥ (3 / 8 : ℝ) := by
  have hcut_eq := gomoryTableauRowCut_eq_rowRhs x1 x4 x5 hrow
  have hx1_cases : x1 ≤ 1 ∨ 1 < x1 := le_or_gt x1 1
  cases hx1_cases with
  | inl hx1_le =>
      have hx1_le' : (x1 : ℝ) ≤ 1 := by
        exact_mod_cast hx1_le
      have hbound : (3 / 8 : ℝ) ≤ (11 / 8 : ℝ) - (x1 : ℝ) + x5 := by
        have hbase : (3 / 8 : ℝ) ≤ (11 / 8 : ℝ) - (x1 : ℝ) := by
          linarith
        exact le_trans hbase (le_add_of_nonneg_right hx5_nonneg)
      rw [hcut_eq]
      exact hbound
  | inr hx1_gt =>
      have hx1_ge : (2 : ℤ) ≤ x1 := by
        simpa using (Int.add_one_le_iff.mpr hx1_gt)
      have hx1_ge' : (2 : ℝ) ≤ (x1 : ℝ) := by
        exact_mod_cast hx1_ge
      have hx5_lower : 4 * (x1 : ℝ) - (11 / 2 : ℝ) ≤ x5 := by
        have hrow_ineq : (x1 : ℝ) - (1 / 4 : ℝ) * x5 ≤ (11 / 8 : ℝ) := by
          linarith
        linarith
      have hbound : (3 / 8 : ℝ) ≤ (11 / 8 : ℝ) - (x1 : ℝ) + x5 := by
        linarith
      rw [hcut_eq]
      exact hbound

/-- Under the stated substitutions, the fixed Gomory-cut left-hand side is the affine expression `35 / 8 - x1 - x2`. -/
theorem gomoryTableauRowCut_eq_afterSubstitution
    (x1 x2 x4 x5 : ℝ)
    (hx4 : x4 = 17 - 8 * x1 - 2 * x2)
    (hx5 : x5 = 3 - x2) :
    (1 / 8 : ℝ) * x4 + (3 / 4 : ℝ) * x5 = (35 / 8 : ℝ) - x1 - x2 := by
  rw [hx4, hx5]
  ring

/-- The fixed Gomory-cut inequality is equivalent to the original bound after the stated substitutions. -/
theorem gomoryTableauRowCut_iff_originalBound
    (x1 x2 x4 x5 : ℝ)
    (hx4 : x4 = 17 - 8 * x1 - 2 * x2)
    (hx5 : x5 = 3 - x2) :
    ((1 / 8 : ℝ) * x4 + (3 / 4 : ℝ) * x5 ≥ (3 / 8 : ℝ) ↔ x1 + x2 ≤ 4) := by
  have hcut_eq := gomoryTableauRowCut_eq_afterSubstitution x1 x2 x4 x5 hx4 hx5
  constructor
  · intro h
    rw [hcut_eq] at h
    linarith
  · intro h
    rw [hcut_eq]
    linarith

end ReasLib.Optimization.IntegerProgramming

namespace ReasLib.Optimization.IntegerProgramming

/-- The weighted sum of coefficient fractional parts equals the right-hand-side fractional part plus an integer gap. -/
private lemma fractWeightedSum_eq_fract_rhs_add_integerGap
    {n : ℕ}
    (a : Fin n → ℝ)
    (a0 : ℝ)
    (z : Fin n → ℤ)
    (hz_eq : ∑ j : Fin n, a j * (z j : ℝ) = a0) :
    ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) =
      Int.fract a0 + ((Int.floor a0 - ∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) := by
  have hsplit :
      a0 =
        ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) +
          ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) := by
    -- Split each coefficient into its floor and fractional parts, then collect the integer block.
    calc
      a0 = ∑ j : Fin n, a j * (z j : ℝ) := hz_eq.symm
      _ = ∑ j : Fin n, (((Int.floor (a j) : ℝ) + Int.fract (a j)) * (z j : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [Int.floor_add_fract]
      _ = ∑ j : Fin n, ((Int.floor (a j) : ℝ) * (z j : ℝ) +
            Int.fract (a j) * (z j : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [add_mul]
      _ = ∑ j : Fin n, (Int.floor (a j) : ℝ) * (z j : ℝ) +
            ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) := by
            rw [Finset.sum_add_distrib]
      _ = ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) +
            ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) := by
            congr 1
            calc
              ∑ j : Fin n, (Int.floor (a j) : ℝ) * (z j : ℝ)
                  = ∑ j : Fin n, ((Int.floor (a j) * z j : ℤ) : ℝ) := by
                      refine Finset.sum_congr rfl ?_
                      intro j _
                      simp
              _ = ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) := by
                    simpa only [Int.coe_castAddHom, Int.cast_mul] using (map_sum (Int.castAddHom ℝ) (fun j : Fin n => Int.floor (a j) * z j) Finset.univ).symm
  have hfractSum :
      ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) =
        a0 - ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) := by
    -- Move the integer block to the right-hand side to expose the fractional residual.
    rw [eq_sub_iff_add_eq]
    simpa [add_comm, add_left_comm, add_assoc] using hsplit.symm
  -- Rewrite the residual with the decomposition `a0 = floor a0 + fract a0`.
  calc
    ∑ j : Fin n, Int.fract (a j) * (z j : ℝ)
        = a0 - ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) := hfractSum
    _ = ((Int.floor a0 : ℝ) + Int.fract a0) -
          ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) := by
          congr 1
          exact (Int.floor_add_fract a0).symm
    _ = Int.fract a0 +
          ((Int.floor a0 : ℝ) - ((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ)) := by
          rw [sub_eq_add_neg]
          rw [add_assoc]
          rw [add_left_comm (Int.floor a0 : ℝ) (Int.fract a0)
            (-((∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ))]
          rfl
    _ = Int.fract a0 +
          ((Int.floor a0 - ∑ j : Fin n, Int.floor (a j) * z j : ℤ) : ℝ) := by
          rw [Int.cast_sub]

/-- A nonnegative sum of a fractional part and an integer shift has a nonnegative shift. -/
private lemma integerGap_nonneg_of_fractionalSum_nonneg
    (a0 : ℝ)
    (k : ℤ)
    (h_nonneg : 0 ≤ Int.fract a0 + (k : ℝ)) :
    0 ≤ k := by
  by_cases hk : 0 ≤ k
  · exact hk
  · -- A negative integer shift is at most `-1`, which contradicts `fract a0 < 1`.
    have hk_lt : k < 0 := lt_of_not_ge hk
    have hk_le : k ≤ -1 := by
      exact Int.lt_add_one_iff.mp (by simpa using hk_lt)
    have hk_real : (k : ℝ) ≤ -1 := by
      exact_mod_cast hk_le
    have hsum_lt : Int.fract a0 + (k : ℝ) < 0 := by
      have hbound : Int.fract a0 + (k : ℝ) ≤ Int.fract a0 + (-1 : ℝ) := by
        simpa [add_comm] using add_le_add_left hk_real (Int.fract a0)
      have hright_lt : Int.fract a0 + (-1 : ℝ) < 0 := by
        simpa [sub_eq_add_neg] using sub_neg.mpr (Int.fract_lt_one a0)
      exact lt_of_le_of_lt hbound hright_lt
    exact False.elim ((not_lt_of_ge h_nonneg) hsum_lt)

/-- The Gomory fractional-cut inequality for an explicit nonnegative integer vector. -/
private lemma gomoryFractionalCutCore
    {n : ℕ}
    (a : Fin n → ℝ)
    (a0 : ℝ)
    (z : Fin n → ℤ)
    (hz_nonneg : 0 ≤ z)
    (hz_eq : ∑ j : Fin n, a j * (z j : ℝ) = a0) :
    ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) ≥ Int.fract a0 := by
  let k : ℤ := Int.floor a0 - ∑ j : Fin n, Int.floor (a j) * z j
  have hsum_eq :
      ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) = Int.fract a0 + (k : ℝ) := by
    -- Normalize the row equation to a fractional sum plus an integer gap.
    simpa [k] using fractWeightedSum_eq_fract_rhs_add_integerGap a a0 z hz_eq
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) := by
    -- Every summand is nonnegative because both the coefficient fractions and coordinates are.
    refine Finset.sum_nonneg ?_
    intro j _
    have hzj_nonneg : (0 : ℝ) ≤ (z j : ℝ) := by
      exact_mod_cast hz_nonneg j
    exact mul_nonneg (Int.fract_nonneg (a j)) hzj_nonneg
  have hk_nonneg : 0 ≤ k := by
    -- The normalized sum cannot be negative, so the integer gap cannot be negative either.
    refine integerGap_nonneg_of_fractionalSum_nonneg a0 k ?_
    simpa [hsum_eq] using hsum_nonneg
  have hk_real : 0 ≤ (k : ℝ) := by
    exact_mod_cast hk_nonneg
  -- Adding a nonnegative integer gap to `fract a0` preserves the desired lower bound.
  calc
    ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) = Int.fract a0 + (k : ℝ) := hsum_eq
    _ ≥ Int.fract a0 := by
          exact le_add_of_nonneg_right hk_real

/-- The Gomory fractional-cut validity theorem for a nonnegative point in the integer lattice `ℤ^n` satisfying a finite row equality. -/
theorem gomoryFractionalCutValid
    {n : ℕ}
    (a : Fin n → ℝ)
    (a0 : ℝ)
    (x : Fin n → ℝ)
    (hx_nonneg : 0 ≤ x)
    (hx_int : x ∈ ℤ^n)
    (hx_eq : ∑ j : Fin n, a j * x j = a0) :
    ∑ j : Fin n, Int.fract (a j) * x j ≥ Int.fract a0 := by
  rcases (mem_integerVectors_iff.mp hx_int) with ⟨z, rfl⟩
  have hz_nonneg : 0 ≤ z := by
    -- Transfer the ambient nonnegativity hypothesis to the integer coordinates.
    intro j
    have hzj_nonneg : (0 : ℝ) ≤ (z j : ℝ) := by
      simpa using hx_nonneg j
    exact_mod_cast hzj_nonneg
  -- The main theorem is the lattice-owner wrapper around the explicit integer-coordinate core.
  simpa using gomoryFractionalCutCore a a0 z hz_nonneg hx_eq

/-- The Gomory fractional-cut validity theorem for an explicitly integer-valued point. -/
theorem gomoryFractionalCutValid_of_int
    {n : ℕ}
    (a : Fin n → ℝ)
    (a0 : ℝ)
    (z : Fin n → ℤ)
    (hz_nonneg : 0 ≤ z)
    (hz_eq : ∑ j : Fin n, a j * (z j : ℝ) = a0) :
    ∑ j : Fin n, Int.fract (a j) * (z j : ℝ) ≥ Int.fract a0 := by
  refine gomoryFractionalCutValid a a0 (fun j ↦ (z j : ℝ)) ?_ ?_ hz_eq
  · intro j
    change (0 : ℝ) ≤ (z j : ℝ)
    exact_mod_cast hz_nonneg j
  · exact mem_integerVectors_iff.mpr ⟨z, rfl⟩


end ReasLib.Optimization.IntegerProgramming

namespace ReasLib.Optimization.IntegerProgramming

variable {I N : Type}

/-- the mixed-integer tableau
lattice consists of points with integral coordinates on the left summand. -/
def tableau_mixed_integer_lattice : Set (Sum I N → ℝ) :=
  {x | ∀ i : I, ∃ z : ℤ, x (Sum.inl i) = (z : ℝ)}

variable [Fintype N]

/-- the rational tableau
relaxation records its row equations and nonnegative nonbasic coordinates. -/
abbrev rationalTableauCornerRelaxation
    (abar : I → N → ℚ)
    (bbar : I → ℚ) : Set (Sum I N → ℝ) :=
  {x |
    (∀ i : I,
      x (Sum.inl i) = (bbar i : ℝ) - ∑ j : N, (abar i j : ℝ) * x (Sum.inr j)) ∧
      ∀ j : N, 0 ≤ x (Sum.inr j)}

/-- membership in the rational
tableau relaxation exposes its row equations and nonnegativity conditions. -/
@[simp] theorem mem_rationalTableauCornerRelaxation_iff
    (abar : I → N → ℚ)
    (bbar : I → ℚ)
    (x : Sum I N → ℝ) :
    x ∈ rationalTableauCornerRelaxation abar bbar ↔
      (∀ i : I,
        x (Sum.inl i) = (bbar i : ℝ) - ∑ j : N, (abar i j : ℝ) * x (Sum.inr j)) ∧
        ∀ j : N, 0 ≤ x (Sum.inr j) := by
  -- The local tableau set was defined directly by these two conditions.
  exact Iff.rfl

/-- the tableau apex has the
right-hand side on basic coordinates and zero on nonbasic coordinates. -/
def tableauCornerBasePoint
    (bbar : I → ℚ) : Sum I N → ℝ :=
  Sum.elim (fun i ↦ (bbar i : ℝ)) (fun _ ↦ 0)

/-- the tableau apex satisfies
every row equation and every nonbasic nonnegativity constraint. -/
theorem tableauCornerBasePoint_mem_rationalTableauCornerRelaxation
    (abar : I → N → ℚ)
    (bbar : I → ℚ) :
    tableauCornerBasePoint bbar ∈ rationalTableauCornerRelaxation abar bbar := by
  -- Zero nonbasic coordinates make the row sums vanish and satisfy nonnegativity.
  refine (mem_rationalTableauCornerRelaxation_iff abar bbar _).2 ⟨?_, ?_⟩
  · intro i
    simp [tableauCornerBasePoint]
  · intro j
    simp [tableauCornerBasePoint]



variable {B N : Type} [Fintype N]

/-- The feasible region of a pure Gomory relaxation: the tableau relaxation together
with integrality of the nonbasic block. -/
def pure_gomory_relaxation_feasible_region
    (abar : B → N → ℚ)
    (bbar : B → ℚ) : Set (Sum B N → ℝ) :=
  {x |
    x ∈ rationalTableauCornerRelaxation abar bbar ∧
      ∀ j : N, ∃ z : ℤ, x (Sum.inr j) = (z : ℝ)}

/-- The feasible region coincides with the tableau relaxation together
with the mixed-integer lattice condition on the nonbasic block after swapping summands. -/
theorem pure_gomory_relaxation_feasible_region.eq_inter_swap_mixed_integer_lattice
    (abar : B → N → ℚ)
    (bbar : B → ℚ) :
    pure_gomory_relaxation_feasible_region abar bbar =
      rationalTableauCornerRelaxation abar bbar ∩
        {x | x ∘ Sum.swap ∈ tableau_mixed_integer_lattice} := by
  ext x
  constructor
  · rintro ⟨hxRelax, hxNonbasic⟩
    refine ⟨hxRelax, ?_⟩
    simpa [Function.comp, tableau_mixed_integer_lattice] using hxNonbasic
  · rintro ⟨hxRelax, hxSwap⟩
    refine ⟨hxRelax, ?_⟩
    simpa [Function.comp, tableau_mixed_integer_lattice] using hxSwap

/-- Membership in `pure_gomory_relaxation_feasible_region abar bbar` means belonging to the
tableau relaxation and having integral nonbasic coordinates. -/
@[simp] theorem mem_pure_gomory_relaxation_feasible_region_iff
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (x : Sum B N → ℝ) :
    x ∈ pure_gomory_relaxation_feasible_region abar bbar ↔
      x ∈ rationalTableauCornerRelaxation abar bbar ∧
        ∀ j : N, ∃ z : ℤ, x (Sum.inr j) = (z : ℝ) :=
  Iff.rfl

/-- The transformed objective value of a point in the Gomory relaxation, with the constant term
omitted so that only the reduced-cost contribution `-∑ j ∈ N, c̄_j x_j` remains. -/
noncomputable def pure_gomory_relaxation_objective
    (reducedCosts : N → ℚ)
    (x : Sum B N → ℝ) : ℝ :=
  -∑ j : N, (reducedCosts j : ℝ) * x (Sum.inr j)

/-- The transformed objective values attained on the pure Gomory relaxation feasible region. -/
noncomputable def pure_gomory_relaxation_objective_values
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ)
    : Set ℝ :=
  pure_gomory_relaxation_objective reducedCosts '' pure_gomory_relaxation_feasible_region abar bbar

/-- Membership in `pure_gomory_relaxation_objective_values abar bbar reducedCosts` means that some
pure-Gomory-feasible point attains the value `r`. -/
theorem mem_pure_gomory_relaxation_objective_values_iff
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ)
    (r : ℝ) :
    r ∈ pure_gomory_relaxation_objective_values abar bbar reducedCosts ↔
      ∃ x : Sum B N → ℝ,
        x ∈ pure_gomory_relaxation_feasible_region abar bbar ∧
          pure_gomory_relaxation_objective reducedCosts x = r :=
  Iff.rfl

/-- A totalized matrix inverse, using the nonsingular inverse when the determinant is a unit and zero otherwise. -/
noncomputable def pure_gomory_matrix_inv {α B : Type} [Fintype B] [DecidableEq B]
    [CommRing α] (M : Matrix B B α) : Matrix B B α :=
  by classical exact if h : IsUnit (M.det) then (Matrix.nonsingInvUnit M h : Matrix B B α) else 0

/-- The tableau coefficients `Ā = A_B⁻¹ A_N` attached to the integer basis block `A_B`. -/
noncomputable def pure_gomory_basis_abar
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (AN : Matrix B N ℤ) : B → N → ℚ :=
  fun i j ↦
    ((pure_gomory_matrix_inv (AB.map (Int.castRingHom ℚ)) * (AN.map (Int.castRingHom ℚ))) i j)

/-- The transformed right-hand side `b̄ = A_B⁻¹ b` attached to the integer basis block `A_B`. -/
noncomputable def pure_gomory_basis_bbar
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (b : B → ℤ) : B → ℚ :=
  fun i ↦
    ((pure_gomory_matrix_inv (AB.map (Int.castRingHom ℚ))).mulVec (fun k ↦ (b k : ℚ)) i)

/-- The reduced costs `c̄_N = c_B A_B⁻¹ A_N - c_N` attached to the integer basis block `A_B`. -/
noncomputable def pure_gomory_basis_reduced_costs
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (AN : Matrix B N ℤ)
    (cB : B → ℤ)
    (cN : N → ℤ) : N → ℚ :=
  fun j ↦
    (((fun i ↦ (cB i : ℚ)) ᵥ*
          ((pure_gomory_matrix_inv (AB.map (Int.castRingHom ℚ))) * (AN.map (Int.castRingHom ℚ)))) j -
      (cN j : ℚ))

/-- A point of the pure Gomory relaxation is optimal when it is feasible and attains the greatest
transformed objective value. -/
structure pure_gomory_relaxation_optimal_solution
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ)
    (x : Sum B N → ℝ) : Prop where
  feasible : x ∈ pure_gomory_relaxation_feasible_region abar bbar
  isGreatest :
    IsGreatest
      (pure_gomory_relaxation_objective_values abar bbar reducedCosts)
      (pure_gomory_relaxation_objective reducedCosts x)

/-- Construct an optimal pure Gomory solution from feasibility and greatestness of its objective. -/
def pure_gomory_relaxation_optimal_solution.make
    {abar : B → N → ℚ} {bbar : B → ℚ} {reducedCosts : N → ℚ}
    {x : Sum B N → ℝ}
    (feasible : x ∈ pure_gomory_relaxation_feasible_region abar bbar)
    (isGreatest : IsGreatest (pure_gomory_relaxation_objective_values abar bbar reducedCosts)
      (pure_gomory_relaxation_objective reducedCosts x)) :
    pure_gomory_relaxation_optimal_solution abar bbar reducedCosts x :=
  ⟨feasible, isGreatest⟩

/-- An optimal pure Gomory solution attains one of the recorded transformed objective values. -/
theorem pure_gomory_relaxation_optimal_solution.objective_mem
    {abar : B → N → ℚ}
    {bbar : B → ℚ}
    {reducedCosts : N → ℚ}
    {x : Sum B N → ℝ}
    (hx : pure_gomory_relaxation_optimal_solution abar bbar reducedCosts x) :
    pure_gomory_relaxation_objective reducedCosts x ∈
      pure_gomory_relaxation_objective_values abar bbar reducedCosts :=
  hx.isGreatest.1

/-- the tableau apex is feasible
for the pure Gomory relaxation. -/
theorem tableauCornerBasePoint_mem_pure_gomory_relaxation_feasible_region
    (abar : B → N → ℚ)
    (bbar : B → ℚ) :
    tableauCornerBasePoint bbar ∈ pure_gomory_relaxation_feasible_region abar bbar := by
  -- Reuse feasibility of the tableau apex and witness integrality of every zero coordinate.
  refine (mem_pure_gomory_relaxation_feasible_region_iff abar bbar _).2 ⟨?_, ?_⟩
  · exact tableauCornerBasePoint_mem_rationalTableauCornerRelaxation abar bbar
  · intro j
    refine ⟨0, ?_⟩
    simp [tableauCornerBasePoint]

/-- strict positivity of all
reduced costs forces every nonbasic coordinate of an optimal solution to vanish. -/
theorem pure_gomory_relaxation_optimal_solution.nonbasic_eq_zero_of_strict
    {abar : B → N → ℚ}
    {bbar : B → ℚ}
    {reducedCosts : N → ℚ}
    {x : Sum B N → ℝ}
    (hx : pure_gomory_relaxation_optimal_solution abar bbar reducedCosts x)
    (hstrict : ∀ j : N, 0 < reducedCosts j) :
    ∀ j : N, x (Sum.inr j) = 0 := by
  classical
  -- The feasible apex supplies the zero objective value against which optimality is compared.
  have hapexFeasible :
      tableauCornerBasePoint bbar ∈ pure_gomory_relaxation_feasible_region abar bbar :=
    tableauCornerBasePoint_mem_pure_gomory_relaxation_feasible_region abar bbar
  have hapexObjective :
      pure_gomory_relaxation_objective reducedCosts (tableauCornerBasePoint bbar) = 0 := by
    simp [pure_gomory_relaxation_objective, tableauCornerBasePoint]
  have hzeroMem :
      (0 : ℝ) ∈ pure_gomory_relaxation_objective_values abar bbar reducedCosts := by
    refine (mem_pure_gomory_relaxation_objective_values_iff abar bbar reducedCosts 0).2 ?_
    exact ⟨tableauCornerBasePoint bbar, hapexFeasible, hapexObjective⟩
  have hobjectiveNonnegative : 0 ≤ pure_gomory_relaxation_objective reducedCosts x :=
    hx.isGreatest.2 hzeroMem
  -- Feasibility and strict reduced-cost positivity make every term in the objective sum nonnegative.
  have hnonbasicNonnegative : ∀ j : N, 0 ≤ x (Sum.inr j) :=
    ((mem_rationalTableauCornerRelaxation_iff abar bbar x).1
      ((mem_pure_gomory_relaxation_feasible_region_iff abar bbar x).1 hx.feasible).1).2
  have hcostPositive : ∀ j : N, (0 : ℝ) < (reducedCosts j : ℝ) := by
    intro j
    exact_mod_cast hstrict j
  have htermNonnegative :
      ∀ j : N, 0 ≤ (reducedCosts j : ℝ) * x (Sum.inr j) := by
    intro j
    exact mul_nonneg (hcostPositive j).le (hnonbasicNonnegative j)
  have hsumNonnegative :
      0 ≤ ∑ j : N, (reducedCosts j : ℝ) * x (Sum.inr j) :=
    Finset.sum_nonneg fun j _ ↦ htermNonnegative j
  have hsumNonpositive :
      ∑ j : N, (reducedCosts j : ℝ) * x (Sum.inr j) ≤ 0 := by
    simpa [pure_gomory_relaxation_objective, neg_nonneg] using hobjectiveNonnegative
  have hsumZero :
      ∑ j : N, (reducedCosts j : ℝ) * x (Sum.inr j) = 0 :=
    le_antisymm hsumNonpositive hsumNonnegative
  -- A finite sum of nonnegative terms is zero only coordinatewise; cancel each positive cost.
  intro j
  have htermZero : (reducedCosts j : ℝ) * x (Sum.inr j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ htermNonnegative k)).1 hsumZero j (Finset.mem_univ j)
  exact (mul_eq_zero.mp htermZero).resolve_left (ne_of_gt (hcostPositive j))

/-- the determinant row bound
makes all basic coordinates of every strict-reduced-cost optimum nonnegative. -/
theorem pure_gomory_relaxation_optimal_solution.basic_coordinates_nonnegative_of_row_bound
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ)
    (hdet : AB.det ≠ 0)
    (rowMax : B → ℚ)
    (hrowMax :
      ∀ i : B,
        IsGreatest
          (Set.insert 0 (Set.range (abar i)))
          (rowMax i))
    (hstrictReducedCosts : ∀ j : N, 0 < reducedCosts j)
    (hbound :
      ∀ i : B,
        bbar i ≥ ((Int.natAbs AB.det : ℚ) - 1) * rowMax i) :
    ∀ x : Sum B N → ℝ,
      pure_gomory_relaxation_optimal_solution abar bbar reducedCosts x →
        ∀ i : B, 0 ≤ x (Sum.inl i) := by
  intro x hx i
  -- Strict optimality first removes the complete nonbasic contribution from the tableau row.
  have hnonbasicZero : ∀ j : N, x (Sum.inr j) = 0 :=
    hx.nonbasic_eq_zero_of_strict hstrictReducedCosts
  have hbasicEquation :
      x (Sum.inl i) = (bbar i : ℝ) -
        ∑ j : N, (abar i j : ℝ) * x (Sum.inr j) :=
    ((mem_rationalTableauCornerRelaxation_iff abar bbar x).1
      ((mem_pure_gomory_relaxation_feasible_region_iff abar bbar x).1 hx.feasible).1).1 i
  have hbasicValue : x (Sum.inl i) = (bbar i : ℝ) := by
    simpa [hnonbasicZero] using hbasicEquation
  -- A nonzero integral determinant makes `|det A_B| - 1` nonnegative.
  have hdetNatAbsPositive : 0 < Int.natAbs AB.det := Int.natAbs_pos.mpr hdet
  have hdetNatAbsOne : 1 ≤ Int.natAbs AB.det := hdetNatAbsPositive
  have hdetFactorNonnegative : (0 : ℚ) ≤ (Int.natAbs AB.det : ℚ) - 1 := by
    apply sub_nonneg.mpr
    exact_mod_cast hdetNatAbsOne
  -- Since zero is one of the row candidates, its greatest element is nonnegative.
  have hrowMaxNonnegative : 0 ≤ rowMax i := by
    exact (hrowMax i).2 (Set.mem_insert 0 (Set.range (abar i)))
  have hbbarNonnegative : 0 ≤ bbar i :=
    le_trans (mul_nonneg hdetFactorNonnegative hrowMaxNonnegative) (hbound i)
  have hbbarRealNonnegative : (0 : ℝ) ≤ (bbar i : ℝ) := by
    exact_mod_cast hbbarNonnegative
  -- Substitute the now-constant basic row and finish with the cast row bound.
  rw [hbasicValue]
  exact hbbarRealNonnegative

/-- The integer basis block `A_B` has nonzero determinant, the reduced costs `c̄_N`
are nonnegative, and multiplication by `|det A_B|` makes the tableau coefficients `Ā`
and right-hand sides `b̄` integral. -/
structure pure_gomory_basis_tableau_data
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ) : Prop where
  det_ne_zero : AB.det ≠ 0
  dual_feasible : ∀ j : N, 0 ≤ reducedCosts j
  det_clears_abar :
    ∀ i : B, ∀ j : N, ∃ z : ℤ, (Int.natAbs AB.det : ℚ) * abar i j = z
  det_clears_bbar :
    ∀ i : B, ∃ z : ℤ, (Int.natAbs AB.det : ℚ) * bbar i = z

/-- Construct a basis tableau data package from its determinant, dual-feasibility,
and determinant-clearing properties. -/
def pure_gomory_basis_tableau_data.make
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ)
    (det_ne_zero : AB.det ≠ 0)
    (dual_feasible : ∀ j : N, 0 ≤ reducedCosts j)
    (det_clears_abar :
      ∀ i : B, ∀ j : N, ∃ z : ℤ, (Int.natAbs AB.det : ℚ) * abar i j = z)
    (det_clears_bbar :
      ∀ i : B, ∃ z : ℤ, (Int.natAbs AB.det : ℚ) * bbar i = z) :
    pure_gomory_basis_tableau_data AB abar bbar reducedCosts :=
  { det_ne_zero
    dual_feasible
    det_clears_abar
    det_clears_bbar }

/-- Once the tableau data `Ā`, `b̄`, and `c̄_N` are fixed together with
the determinant-clearing integrality consequences of the integer basis block `A_B`, the row bound
`b̄_i ≥ (D - 1) m_i`, where `m_i` is the maximum of `0` and the `i`th row entries of `Ā`, and
strict positivity of the reduced costs force every optimal pure Gomory solution to have
nonnegative basic coordinates. -/
theorem pure_gomory_basis_tableau_data.basic_coordinates_nonnegative_of_optimal_solution
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (reducedCosts : N → ℚ)
    (hbasis : pure_gomory_basis_tableau_data AB abar bbar reducedCosts)
    (rowMax : B → ℚ)
    (hrowMax :
      ∀ i : B,
        IsGreatest
          (Set.insert 0 (Set.range (abar i)))
          (rowMax i))
    (hstrictReducedCosts :
      ∀ j : N, 0 < reducedCosts j)
    (hbound :
      ∀ i : B,
        bbar i ≥ ((Int.natAbs AB.det : ℚ) - 1) * rowMax i) :
    ∀ x : Sum B N → ℝ,
      pure_gomory_relaxation_optimal_solution abar bbar reducedCosts x →
        ∀ i : B, 0 ≤ x (Sum.inl i) := by
  -- The basis package supplies the only field needed by the tableau-level row-bound theorem.
  exact pure_gomory_relaxation_optimal_solution.basic_coordinates_nonnegative_of_row_bound
    AB abar bbar reducedCosts hbasis.det_ne_zero rowMax hrowMax hstrictReducedCosts hbound

/-- Under strict positive reduced costs and a determinant row bound, every optimal pure Gomory relaxation point has nonnegative basic coordinates. -/
theorem pure_gomory_basic_coordinates_nonnegative
    [Fintype B] [DecidableEq B]
    (AB : Matrix B B ℤ)
    (AN : Matrix B N ℤ)
    (b : B → ℤ)
    (cB : B → ℤ)
    (cN : N → ℤ)
    (abar : B → N → ℚ)
    (bbar : B → ℚ)
    (hdet : AB.det ≠ 0)
    (habar :
      abar =
        pure_gomory_basis_abar AB AN)
    (hbbar :
      bbar =
        pure_gomory_basis_bbar AB b)
    (hdualFeasible :
      ∀ j : N,
        0 ≤ pure_gomory_basis_reduced_costs AB AN cB cN j)
    (hstrictReducedCosts :
      ∀ j : N,
        0 < pure_gomory_basis_reduced_costs AB AN cB cN j)
    (rowMax : B → ℚ)
    (hrowMax :
      ∀ i : B,
        IsGreatest
          (Set.insert 0 (Set.range (abar i)))
          (rowMax i))
    (hbound :
      ∀ i : B,
        bbar i ≥ ((Int.natAbs AB.det : ℚ) - 1) * rowMax i) :
    ∀ x : Sum B N → ℝ,
      pure_gomory_relaxation_optimal_solution
          abar
          bbar
          (pure_gomory_basis_reduced_costs AB AN cB cN)
          x →
        ∀ i : B, 0 ≤ x (Sum.inl i) := by
  -- Route correction: strict reduced-cost positivity rules out the tied optima that invalidated
  -- the earlier nonnegative-cost formulation, so the tableau-level argument now applies directly.
  subst abar
  subst bbar
  have hstrictFromDual :
      ∀ j : N, 0 < pure_gomory_basis_reduced_costs AB AN cB cN j := by
    intro j
    exact lt_of_le_of_ne (hdualFeasible j)
      (Ne.symm (ne_of_gt (hstrictReducedCosts j)))
  exact pure_gomory_relaxation_optimal_solution.basic_coordinates_nonnegative_of_row_bound
    AB (pure_gomory_basis_abar AB AN) (pure_gomory_basis_bbar AB b)
      (pure_gomory_basis_reduced_costs AB AN cB cN) hdet rowMax hrowMax hstrictFromDual hbound



end ReasLib.Optimization.IntegerProgramming

section

variable {n : ℕ}

/-- For a tableau row `x_h + ∑_{j ∈ N} ā_j x_j = b̄` with
`f_j = ā_j - ⌊ā_j⌋` and `f₀ = b̄ - ⌊b̄⌋`, the associated Gomory fractional cut
is the halfspace `∑_{j ∈ N} f_j x_j ≥ f₀`. The fractional parts of the rational
coefficients and right-hand side are cast to real numbers. -/
@[expose]
def gomory_fractional_cut
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (Int.fract tableauRhs : ℝ) ≤
      Finset.sum N fun j ↦ (Int.fract (tableauCoeff j) : ℝ) * x j}

/-- Membership in `gomory_fractional_cut N tableauCoeff tableauRhs` is exactly the inequality
`f₀ ≤ ∑_{j ∈ N} f_j x_j` built from the fractional parts of the tableau row coefficients and
right-hand side. -/
@[simp]
theorem mem_gomory_fractional_cut_iff
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ)
    (x : Fin n → ℝ) :
    x ∈ gomory_fractional_cut N tableauCoeff tableauRhs ↔
      (Int.fract tableauRhs : ℝ) ≤
        Finset.sum N fun j ↦ (Int.fract (tableauCoeff j) : ℝ) * x j :=
  Iff.rfl

/-- The equality with a nonnegative slack variable is an extended formulation whose
projection to the original variables is exactly the Gomory fractional cut. -/
theorem gomory_fractional_cut_eq_slack_projection
    (N : Finset (Fin n))
    (tableauCoeff : Fin n → ℚ)
    (tableauRhs : ℚ) :
    Prod.fst '' {xs : (Fin n → ℝ) × ℝ |
      (Finset.sum N fun j ↦ -((Int.fract (tableauCoeff j) : ℝ) * xs.1 j)) + xs.2 =
          -(Int.fract tableauRhs : ℝ) ∧
        0 ≤ xs.2} =
      gomory_fractional_cut N tableauCoeff tableauRhs := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨⟨x', s⟩, hs, rfl⟩
    rcases hs with ⟨hs_eq, hs_nonneg⟩
    set cutValue : ℝ :=
      Finset.sum N fun j ↦ (Int.fract (tableauCoeff j) : ℝ) * x' j
    have hs_eq' : -cutValue + s = -(Int.fract tableauRhs : ℝ) := by
      simpa [cutValue] using hs_eq
    rw [mem_gomory_fractional_cut_iff]
    linarith
  · intro x hx
    rw [mem_gomory_fractional_cut_iff] at hx
    set cutValue : ℝ :=
      Finset.sum N fun j ↦ (Int.fract (tableauCoeff j) : ℝ) * x j
    refine ⟨(x, cutValue - (Int.fract tableauRhs : ℝ)), ?_, rfl⟩
    constructor
    · have hneg :
          Finset.sum N (fun j ↦ -((Int.fract (tableauCoeff j) : ℝ) * x j)) = -cutValue := by
        simp [cutValue]
      linarith
    · simpa [cutValue] using hx


end
