/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import Mathlib.RingTheory.PicardGroup

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.MilnorLineUnits

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: the upper elementary `2 × 2` matrix with
off-diagonal entry `t`. -/
def equalEndpointElementaryUpper (t : Polynomial k) :
    Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  !![1, t; 0, 1]

/-- Helper for Chap10 Example 10 55 5: the lower elementary `2 × 2` matrix with
off-diagonal entry `t`. -/
def equalEndpointElementaryLower (t : Polynomial k) :
    Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  !![1, 0; t, 1]

/-- Helper for Chap10 Example 10 55 5: an upper elementary matrix has determinant one. -/
theorem equalEndpointElementaryUpper_det (t : Polynomial k) :
    (equalEndpointElementaryUpper (k := k) t).det = 1 := by
  -- The determinant computation reduces to the standard `2 × 2` formula.
  simp [equalEndpointElementaryUpper, Matrix.det_fin_two]

/-- Helper for Chap10 Example 10 55 5: a lower elementary matrix has determinant one. -/
theorem equalEndpointElementaryLower_det (t : Polynomial k) :
    (equalEndpointElementaryLower (k := k) t).det = 1 := by
  -- The determinant computation reduces to the standard `2 × 2` formula.
  simp [equalEndpointElementaryLower, Matrix.det_fin_two]

/-- Helper for Chap10 Example 10 55 5: the explicit elementary `SL₂` path from the identity
to the diagonal matrix with entries `a` and `a⁻¹`. -/
def equalEndpointSL2DiagonalPath (a : kˣ) :
    Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  equalEndpointElementaryUpper (k := k) (Polynomial.X * Polynomial.C ((a : k) - 1)) *
    equalEndpointElementaryLower (k := k) Polynomial.X *
    equalEndpointElementaryUpper (k := k)
      (Polynomial.X * Polynomial.C (((a⁻¹ : kˣ) : k) - 1)) *
    equalEndpointElementaryLower (k := k) (Polynomial.X * Polynomial.C (-(a : k)))

/-- Helper for Chap10 Example 10 55 5: the explicit diagonal path starts at the identity. -/
theorem equalEndpointSL2DiagonalPath_eval_zero (a : kˣ) :
    (equalEndpointSL2DiagonalPath (k := k) a).map (Polynomial.evalRingHom 0) = 1 := by
  -- Each elementary factor specializes to the identity at `X = 0`.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]

/-- Helper for Chap10 Example 10 55 5: the explicit diagonal path ends at
`diag(a, a⁻¹)`. -/
theorem equalEndpointSL2DiagonalPath_eval_one (a : kˣ) :
    (equalEndpointSL2DiagonalPath (k := k) a).map (Polynomial.evalRingHom 1) =
      !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] := by
  have ha0 : (a : k) ≠ 0 := Units.ne_zero a
  -- The four elementary matrices multiply to the diagonal matrix at `X = 1`.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
      field_simp [ha0]
      ring
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
      field_simp [ha0]
      ring
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
    · simp [equalEndpointSL2DiagonalPath, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]

/-- Helper for Chap10 Example 10 55 5: every matrix on the explicit diagonal path has
determinant one. -/
theorem equalEndpointSL2DiagonalPath_det (a : kˣ) :
    (equalEndpointSL2DiagonalPath (k := k) a).det = 1 := by
  -- Determinants multiply, and every elementary factor has determinant one.
  simp [equalEndpointSL2DiagonalPath, Matrix.det_mul, equalEndpointElementaryUpper_det,
    equalEndpointElementaryLower_det]

/-- Helper for Chap10 Example 10 55 5: an upper elementary matrix is inverted by negating its
off-diagonal entry. -/
theorem equalEndpointElementaryUpper_mul_neg (t : Polynomial k) :
    equalEndpointElementaryUpper (k := k) t * equalEndpointElementaryUpper (k := k) (-t) = 1 := by
  -- Check the four entries; the off-diagonal terms cancel.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointElementaryUpper]
    · simp [equalEndpointElementaryUpper]
  · fin_cases j
    · simp [equalEndpointElementaryUpper]
    · simp [equalEndpointElementaryUpper]

/-- Helper for Chap10 Example 10 55 5: negating the upper off-diagonal entry also gives a left
inverse. -/
theorem equalEndpointElementaryUpper_neg_mul (t : Polynomial k) :
    equalEndpointElementaryUpper (k := k) (-t) * equalEndpointElementaryUpper (k := k) t = 1 := by
  -- Check the four entries; this is the other cancellation order for the same elementary matrix.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointElementaryUpper]
    · simp [equalEndpointElementaryUpper]
  · fin_cases j
    · simp [equalEndpointElementaryUpper]
    · simp [equalEndpointElementaryUpper]

/-- Helper for Chap10 Example 10 55 5: a lower elementary matrix is inverted by negating its
off-diagonal entry. -/
theorem equalEndpointElementaryLower_mul_neg (t : Polynomial k) :
    equalEndpointElementaryLower (k := k) t * equalEndpointElementaryLower (k := k) (-t) = 1 := by
  -- Check the four entries; the lower off-diagonal terms cancel.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointElementaryLower]
    · simp [equalEndpointElementaryLower]
  · fin_cases j
    · simp [equalEndpointElementaryLower]
    · simp [equalEndpointElementaryLower]

/-- Helper for Chap10 Example 10 55 5: negating the lower off-diagonal entry also gives a left
inverse. -/
theorem equalEndpointElementaryLower_neg_mul (t : Polynomial k) :
    equalEndpointElementaryLower (k := k) (-t) * equalEndpointElementaryLower (k := k) t = 1 := by
  -- Check the four entries; this is the other cancellation order for the lower elementary matrix.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointElementaryLower]
    · simp [equalEndpointElementaryLower]
  · fin_cases j
    · simp [equalEndpointElementaryLower]
    · simp [equalEndpointElementaryLower]

/-- Helper for Chap10 Example 10 55 5: the upper elementary matrix packaged as a unit. -/
def equalEndpointElementaryUpperUnit (t : Polynomial k) :
    (Matrix (Fin 2) (Fin 2) (Polynomial k))ˣ :=
  { val := equalEndpointElementaryUpper (k := k) t
    inv := equalEndpointElementaryUpper (k := k) (-t)
    val_inv := equalEndpointElementaryUpper_mul_neg (k := k) t
    inv_val := equalEndpointElementaryUpper_neg_mul (k := k) t }

/-- Helper for Chap10 Example 10 55 5: the lower elementary matrix packaged as a unit. -/
def equalEndpointElementaryLowerUnit (t : Polynomial k) :
    (Matrix (Fin 2) (Fin 2) (Polynomial k))ˣ :=
  { val := equalEndpointElementaryLower (k := k) t
    inv := equalEndpointElementaryLower (k := k) (-t)
    val_inv := equalEndpointElementaryLower_mul_neg (k := k) t
    inv_val := equalEndpointElementaryLower_neg_mul (k := k) t }

/-- Helper for Chap10 Example 10 55 5: the explicit diagonal path is a product of elementary
matrix units. -/
def equalEndpointSL2DiagonalPathUnit (a : kˣ) :
    (Matrix (Fin 2) (Fin 2) (Polynomial k))ˣ :=
  equalEndpointElementaryUpperUnit (k := k) (Polynomial.X * Polynomial.C ((a : k) - 1)) *
    equalEndpointElementaryLowerUnit (k := k) Polynomial.X *
    equalEndpointElementaryUpperUnit (k := k)
      (Polynomial.X * Polynomial.C (((a⁻¹ : kˣ) : k) - 1)) *
    equalEndpointElementaryLowerUnit (k := k) (Polynomial.X * Polynomial.C (-(a : k)))

/-- Helper for Chap10 Example 10 55 5: the unit-valued diagonal path has the expected underlying
matrix. -/
theorem equalEndpointSL2DiagonalPathUnit_coe (a : kˣ) :
    ((equalEndpointSL2DiagonalPathUnit (k := k) a :
        (Matrix (Fin 2) (Fin 2) (Polynomial k))ˣ) :
      Matrix (Fin 2) (Fin 2) (Polynomial k)) =
      equalEndpointSL2DiagonalPath (k := k) a := rfl

end
