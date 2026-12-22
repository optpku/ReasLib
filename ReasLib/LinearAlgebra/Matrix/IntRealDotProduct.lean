/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Real dot product with an integer row

Linear objectives with integral coefficients and inequalities defined by
integral normals use the same functional on real vectors.
-/

@[expose] public section

open scoped Matrix

namespace Int

variable {ι : Type*} [Fintype ι]

/-- Evaluate an integer row on a real vector. -/
def realDotProduct (π : ι → ℤ) (x : ι → ℝ) : ℝ :=
  (fun j ↦ (π j : ℝ)) ⬝ᵥ x

/-- First cast the integer entries into the reals, then take the dot product. -/
theorem realDotProduct_def {c : ι → ℤ} {x : ι → ℝ} :
    realDotProduct c x = (fun j ↦ (c j : ℝ)) ⬝ᵥ x :=
  rfl

/-- Coordinate sum for the real functional. -/
theorem realDotProduct_eq_sum (π : ι → ℤ) (x : ι → ℝ) :
    realDotProduct π x = ∑ j, (π j : ℝ) * x j :=
  rfl

/-- Translation along a line. -/
theorem realDotProduct_add_smul (π : ι → ℤ) (x y : ι → ℝ) (a : ℝ) :
    realDotProduct π (x + a • y) = realDotProduct π x + a * realDotProduct π y := by
  simp only [realDotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- The functional commutes with affine interpolation. -/
theorem realDotProduct_lineMap (π : ι → ℤ) (x y : ι → ℝ) (t : ℝ) :
    realDotProduct π ((1 - t) • x + t • y) =
      (1 - t) * realDotProduct π x + t * realDotProduct π y := by
  simp only [realDotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Negating the integer row flips the sign of the result. -/
theorem realDotProduct_neg (π : ι → ℤ) (x : ι → ℝ) :
    realDotProduct (-π) x = -realDotProduct π x := by
  simp [realDotProduct_eq_sum]

end Int
