/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.IntegerProgramming.Integral
public import Mathlib.Data.Rat.Floor
public import ReasLib.Optimization.IntegerProgramming.CommonDenominator
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.MixedInteger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer presentations of rational polyhedra

Clearing denominators row by row gives an equivalent inequality system with an
integer matrix and integer right-hand side, using the same number of rows. The
cleared slack at an integer point is integral and has the same sign as the
original row slack. For an integer coefficient matrix and a rational right-hand
side, flooring the bounds preserves the real feasible set if that set is integral.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.6, 5.2.2, and 6.5.
-/

public section

open scoped BigOperators Matrix
open ReasLib.Optimization.IntegerProgramming

variable {n : ℕ}

/-- Every rational polyhedron has an equivalent presentation with an integer coefficient
matrix and a rational right-hand side, obtained by clearing each row's denominators. -/
theorem is_rational_polyhedron.exists_integral_matrix_presentation
    {P : Set (Fin n → ℝ)} (hP : is_rational_polyhedron P) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℤ, ∃ b : Fin m → ℚ,
      P = rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b := by
  obtain ⟨m, A, b, hP_eq⟩ := is_rational_polyhedron_iff.mp hP
  let d : Fin m → ℕ := fun i ↦ rational_vector_common_denominator (A i)
  let C : Matrix (Fin m) (Fin n) ℤ :=
    fun i ↦ common_denominator_scaled_vector (A i)
  let e : Fin m → ℚ := fun i ↦ (d i : ℚ) * b i
  refine ⟨m, C, e, hP_eq.trans ?_⟩
  ext x
  rw [mem_rational_matrix_polyhedron, mem_rational_matrix_polyhedron]
  have hrow : ∀ i : Fin m,
      (((C.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ x) i =
        (d i : ℝ) * ((A.map (Rat.castHom ℝ) *ᵥ x) i) := by
    intro i
    have hscaled := common_denominator_scaled_vector_eq_smul (A i)
    -- Cast the rowwise common-denominator identity once, then evaluate the matrix product.
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hcoord := congrFun hscaled j
    norm_num [C, d, Pi.smul_apply] at hcoord
    have hcoordReal :
        (common_denominator_scaled_vector (A i) j : ℝ) =
          (rational_vector_common_denominator (A i) : ℝ) * (A i j : ℝ) := by
      exact_mod_cast hcoord
    simp only [Matrix.map_apply]
    norm_num [C, d]
    rw [hcoordReal]
    ring
  constructor
  · intro hx i
    have hdi_pos : (0 : ℝ) < d i := by
      exact_mod_cast Nat.pos_of_ne_zero (rational_vector_common_denominator_ne_zero (A i))
    have hxi := hx i
    rw [hrow i]
    change (d i : ℝ) * ((A.map (Rat.castHom ℝ) *ᵥ x) i) ≤ (e i : ℝ)
    have he : (e i : ℝ) = (d i : ℝ) * (b i : ℝ) := by
      simp [e, d]
    rw [he]
    exact mul_le_mul_of_nonneg_left hxi hdi_pos.le
  · intro hx i
    have hdi_pos : (0 : ℝ) < d i := by
      exact_mod_cast Nat.pos_of_ne_zero (rational_vector_common_denominator_ne_zero (A i))
    have hxi := hx i
    rw [hrow i] at hxi
    simp only at hxi
    have he : (e i : ℝ) = (d i : ℝ) * (b i : ℝ) := by
      simp [e, d]
    rw [he] at hxi
    exact le_of_mul_le_mul_left hxi hdi_pos

namespace RationalMatrixPolyhedron

variable {m : ℕ}

/-- The augmented rational row `(A i, b i)` whose common denominator
clears the `i`th inequality. -/
@[expose] def augmentedRow
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m) : Fin (n + 1) → ℚ :=
  Fin.append (A i) (fun _ ↦ b i)

/-- The common denominator attached to the augmented row
`(A i, b i)`. -/
@[expose] def rowCommonDenominator
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m) : ℕ :=
  rational_vector_common_denominator (augmentedRow A b i)

/-- The integral coefficient vector obtained by clearing denominators in
the `i`th row. -/
@[expose] def scaledCoeff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m) : Fin n → ℤ :=
  fun j ↦ common_denominator_scaled_vector (augmentedRow A b i) (Fin.castAdd 1 j)

/-- The integral right-hand side obtained by clearing denominators in
the `i`th inequality. -/
@[expose] def scaledRhs
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m) : ℤ :=
  common_denominator_scaled_vector (augmentedRow A b i) (Fin.natAdd n 0)

/-- The denominator-cleared slack of row `i` at the integral vector
`x`. Positive slack means strict violation of the `i`th inequality. -/
@[expose] def scaledSlack
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (x : Fin n → ℤ) : ℤ :=
  ∑ j : Fin n, scaledCoeff A b i j * x j - scaledRhs A b i

/-- The augmented row common denominator is always nonzero. -/
lemma rowCommonDenominator_ne_zero
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m) :
    rowCommonDenominator A b i ≠ 0 := by
  -- This is the rowwise specialization of the common-denominator nonvanishing fact.
  simpa [rowCommonDenominator, augmentedRow] using
    rational_vector_common_denominator_ne_zero (v := augmentedRow A b i)

/-- The cleared row slack is exactly the common denominator times the
rational slack `(A x)_i - b_i`. -/
lemma cast_scaledSlack
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (x : Fin n → ℤ) :
    (((scaledSlack A b i x : ℤ) : ℚ)) =
      (rowCommonDenominator A b i : ℚ) *
        (((A *ᵥ fun k ↦ (x k : ℚ)) i) - b i) := by
  -- Clear denominators once on the augmented row, then collect the scaled row slack.
  have hcoeff :
      ∀ j : Fin n, ((scaledCoeff A b i j : ℤ) : ℚ) =
        (rowCommonDenominator A b i : ℚ) * A i j := by
    intro j
    have hscaled :=
      congrFun (common_denominator_scaled_vector_eq_smul (v := augmentedRow A b i))
        (Fin.castAdd 1 j)
    simpa [scaledCoeff, rowCommonDenominator, augmentedRow] using hscaled
  have hrhs : ((scaledRhs A b i : ℤ) : ℚ) =
      (rowCommonDenominator A b i : ℚ) * b i := by
    have hscaled :=
      congrFun (common_denominator_scaled_vector_eq_smul (v := augmentedRow A b i))
        (Fin.natAdd n 0)
    simpa [scaledRhs, rowCommonDenominator, augmentedRow] using hscaled
  calc
    (((scaledSlack A b i x : ℤ) : ℚ))
        = (∑ j : Fin n, ((scaledCoeff A b i j : ℤ) : ℚ) * (x j : ℚ)) -
            ((scaledRhs A b i : ℤ) : ℚ) := by
              simp [scaledSlack]
    _ = (∑ j : Fin n, ((rowCommonDenominator A b i : ℚ) * A i j) * (x j : ℚ)) -
          ((scaledRhs A b i : ℤ) : ℚ) := by
            refine congrArg (fun t : ℚ ↦ t - ((scaledRhs A b i : ℤ) : ℚ)) ?_
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hcoeff j]
    _ = (∑ j : Fin n, ((rowCommonDenominator A b i : ℚ) * A i j) * (x j : ℚ)) -
          ((rowCommonDenominator A b i : ℚ) * b i) := by
            rw [hrhs]
    _ = (∑ j : Fin n, (rowCommonDenominator A b i : ℚ) * (A i j * (x j : ℚ))) -
          ((rowCommonDenominator A b i : ℚ) * b i) := by
            refine congrArg (fun t : ℚ ↦ t - ((rowCommonDenominator A b i : ℚ) * b i)) ?_
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
    _ = (rowCommonDenominator A b i : ℚ) * (∑ j : Fin n, A i j * (x j : ℚ)) -
          ((rowCommonDenominator A b i : ℚ) * b i) := by
            rw [Finset.mul_sum]
    _ = (rowCommonDenominator A b i : ℚ) *
          ((∑ j : Fin n, A i j * (x j : ℚ)) - b i) := by
            ring
    _ = (rowCommonDenominator A b i : ℚ) *
          (((A *ᵥ fun k ↦ (x k : ℚ)) i) - b i) := by
            simp [Matrix.mulVec, dotProduct]

/-- Positive denominator-cleared slack is equivalent to strict
violation of the original rational row inequality. -/
lemma scaledSlack_pos_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (x : Fin n → ℤ) :
    0 < scaledSlack A b i x ↔ b i < (A *ᵥ fun k ↦ (x k : ℚ)) i := by
  have hden_pos : 0 < (rowCommonDenominator A b i : ℚ) := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr (rowCommonDenominator_ne_zero A b i)
  constructor
  · intro hslack
    have hslackQ : (0 : ℚ) < (((scaledSlack A b i x : ℤ) : ℚ)) := by
      exact_mod_cast hslack
    rw [cast_scaledSlack A b i x] at hslackQ
    have hdiff : (0 : ℚ) < ((A *ᵥ fun k ↦ (x k : ℚ)) i - b i) := by
      nlinarith
    linarith
  · intro hviol
    have hdiff : (0 : ℚ) < ((A *ᵥ fun k ↦ (x k : ℚ)) i - b i) := by
      linarith
    have hslackQ : (0 : ℚ) < (((scaledSlack A b i x : ℤ) : ℚ)) := by
      rw [cast_scaledSlack A b i x]
      nlinarith
    exact_mod_cast hslackQ

/-- A denominator-cleared row slack is nonpositive exactly when the
corresponding rational row inequality is satisfied. -/
lemma scaledSlack_nonpos_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (x : Fin n → ℤ) :
    scaledSlack A b i x ≤ 0 ↔ (A *ᵥ fun k ↦ (x k : ℚ)) i ≤ b i := by
  simpa only [not_lt] using not_congr (scaledSlack_pos_iff A b i x)

/-- Evaluating a row of an integer matrix at an integer-valued vector gives an integer. -/
private lemma integerMatrixRowValueIsInteger
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {x : Fin n → ℝ}
    (hx : x ∈ integerVectors n) (i : Fin m) :
    ∃ z : ℤ,
      (((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ x) i = (z : ℝ) := by
  -- Choose integral coordinates and collect the finite row sum in `ℤ`.
  rcases mem_integerVectors_iff.mp hx with ⟨u, rfl⟩
  refine ⟨∑ j : Fin n, A i j * u j, ?_⟩
  simp [Matrix.mulVec, dotProduct, Function.comp_apply]

/-- Flooring the rational right-hand side of an integer coefficient system preserves its
real feasible set if that set is an integral polyhedron. -/
theorem eq_floor_rhs_of_is_integral
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℚ)
    (hIntegral : is_integral
      (rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b)) :
    rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b =
      rational_matrix_polyhedron (A.map (Int.castRingHom ℚ))
        (Int.cast ∘ fun i ↦ Int.floor (b i)) := by
  ext x
  constructor
  · intro hx
    rw [is_integral_iff] at hIntegral
    rw [hIntegral] at hx
    -- It suffices to check the floored inequalities on the integral generators.
    refine convexHull_min ?_ ?_ hx
    · rintro y ⟨hyFeasible, hyIntegral⟩
      have hyInteger : y ∈ integerVectors n := by
        rcases hyIntegral with ⟨u, hu⟩
        exact mem_integerVectors_iff.mpr ⟨u, hu.symm⟩
      rw [mem_rational_matrix_polyhedron]
      intro i
      obtain ⟨z, hz⟩ := integerMatrixRowValueIsInteger A hyInteger i
      have hzRat : (z : ℚ) ≤ b i := by
        have hzReal := hyFeasible i
        rw [hz] at hzReal
        norm_num at hzReal
        exact hzReal
      have hzFloor : z ≤ Int.floor (b i) := Int.le_floor.mpr hzRat
      rw [hz]
      have hzFloorReal : (z : ℝ) ≤ (Int.floor (b i) : ℝ) := by
        exact_mod_cast hzFloor
      simpa using hzFloorReal
    · exact convex_primal_feasible_region
        ((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ))
        (fun i ↦ (((Int.floor (b i) : ℤ) : ℚ) : ℝ))
  · intro hx
    rw [mem_rational_matrix_polyhedron] at hx ⊢
    intro i
    have hFloorLe : (((Int.floor (b i) : ℤ) : ℚ) : ℝ) ≤ (b i : ℝ) := by
      exact (Rat.cast_le).mpr (Int.floor_le (b i))
    exact (hx i).trans hFloorLe

/-- Clearing denominators in each augmented rational row gives an equivalent system with
integer coefficients and right-hand sides and the same number of rows. -/
lemma exists_int_system
    {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ∃ Aint : Matrix (Fin m) (Fin n) ℤ,
      ∃ bint : Fin m → ℤ,
        rational_matrix_polyhedron A b =
          primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := by
  let rowDen : Fin m → ℕ := rowCommonDenominator A b
  let Aint : Matrix (Fin m) (Fin n) ℤ := scaledCoeff A b
  let bint : Fin m → ℤ := scaledRhs A b
  refine ⟨Aint, bint, ?_⟩
  ext x
  rw [mem_rational_matrix_polyhedron, mem_primal_feasible_region_iff]
  constructor
  · intro hx i
    have hden_ne_zero : rowDen i ≠ 0 :=
      rowCommonDenominator_ne_zero A b i
    have hden_pos : 0 < (rowDen i : ℝ) := by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr hden_ne_zero
    have hrowScaled :
        (fun j ↦ (Aint i j : ℝ)) = (rowDen i : ℝ) • fun j ↦ (A i j : ℝ) := by
      funext j
      have hscaled := congrFun (common_denominator_scaled_vector_eq_smul_real (augmentedRow A b i))
        (Fin.castAdd 1 j)
      simpa [Aint, scaledCoeff, rowDen, rowCommonDenominator, augmentedRow] using hscaled
    have hrhsScaled :
        (bint i : ℝ) = (rowDen i : ℝ) * (b i : ℝ) := by
      have hscaled := congrFun (common_denominator_scaled_vector_eq_smul_real (augmentedRow A b i))
        (Fin.natAdd n 0)
      simpa [bint, scaledRhs, rowDen, rowCommonDenominator, augmentedRow] using hscaled
    have hmulScaled :
        ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i =
          (rowDen i : ℝ) * (((A.map (Rat.castHom ℝ)) *ᵥ x) i) := by
      calc
        ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i
            = (fun j ↦ (Aint i j : ℝ)) ⬝ᵥ x := by
                simp [Matrix.mulVec]
        _ = ((rowDen i : ℝ) • fun j ↦ (A i j : ℝ)) ⬝ᵥ x := by
              rw [hrowScaled]
        _ = (rowDen i : ℝ) * ((fun j ↦ (A i j : ℝ)) ⬝ᵥ x) := by
              simp [dotProduct, Pi.smul_apply, Finset.mul_sum, mul_assoc]
        _ = (rowDen i : ℝ) * (((A.map (Rat.castHom ℝ)) *ᵥ x) i) := by
              simp [Matrix.mulVec]
    -- Multiplying a valid rational row by its positive denominator preserves the inequality.
    change ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i ≤ (bint i : ℝ)
    rw [hmulScaled, hrhsScaled]
    exact mul_le_mul_of_nonneg_left (hx i) hden_pos.le
  · intro hx i
    have hden_ne_zero : rowDen i ≠ 0 :=
      rowCommonDenominator_ne_zero A b i
    have hden_pos : 0 < (rowDen i : ℝ) := by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr hden_ne_zero
    have hrowScaled :
        (fun j ↦ (Aint i j : ℝ)) = (rowDen i : ℝ) • fun j ↦ (A i j : ℝ) := by
      funext j
      have hscaled := congrFun (common_denominator_scaled_vector_eq_smul_real (augmentedRow A b i))
        (Fin.castAdd 1 j)
      simpa [Aint, scaledCoeff, rowDen, rowCommonDenominator, augmentedRow] using hscaled
    have hrhsScaled :
        (bint i : ℝ) = (rowDen i : ℝ) * (b i : ℝ) := by
      have hscaled := congrFun (common_denominator_scaled_vector_eq_smul_real (augmentedRow A b i))
        (Fin.natAdd n 0)
      simpa [bint, scaledRhs, rowDen, rowCommonDenominator, augmentedRow] using hscaled
    have hmulScaled :
        ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i =
          (rowDen i : ℝ) * (((A.map (Rat.castHom ℝ)) *ᵥ x) i) := by
      calc
        ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i
            = (fun j ↦ (Aint i j : ℝ)) ⬝ᵥ x := by
                simp [Matrix.mulVec]
        _ = ((rowDen i : ℝ) • fun j ↦ (A i j : ℝ)) ⬝ᵥ x := by
              rw [hrowScaled]
        _ = (rowDen i : ℝ) * ((fun j ↦ (A i j : ℝ)) ⬝ᵥ x) := by
              simp [dotProduct, Pi.smul_apply, Finset.mul_sum, mul_assoc]
        _ = (rowDen i : ℝ) * (((A.map (Rat.castHom ℝ)) *ᵥ x) i) := by
              simp [Matrix.mulVec]
    have hscaledLe :
        (rowDen i : ℝ) * (((A.map (Rat.castHom ℝ)) *ᵥ x) i) ≤
          (rowDen i : ℝ) * (b i : ℝ) := by
      have hx' : ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i ≤ (bint i : ℝ) := hx i
      rw [hmulScaled, hrhsScaled] at hx'
      exact hx'
    -- Divide by the same positive denominator to recover the original rational row.
    nlinarith

end RationalMatrixPolyhedron
