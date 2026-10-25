/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

variable {m n : ℕ}

/-- Given a real matrix `A` with `A * A.transpose` invertible, a right-hand side `b`, and an
initial point `x0` in the nonnegative orthant, the affine-feasibility sequence starts at `x0`
and applies the update `x ↦ (x - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ x - b)))⁺`. -/
def nonnegative_affine_feasibility_method
    (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
    (x0 : Set.Ici (0 : Fin n → ℝ)) : ℕ → Set.Ici (0 : Fin n → ℝ)
  | 0 => x0
  | k + 1 =>
      let xk := nonnegative_affine_feasibility_method A b x0 k
      ⟨((xk : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (xk : Fin n → ℝ) - b)))⁺,
        posPart_nonneg
          ((xk : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (xk : Fin n → ℝ) - b)))⟩

variable (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
variable (x0 : Set.Ici (0 : Fin n → ℝ))

/-- The nonnegative affine-feasibility sequence starts at the prescribed initial point. -/
theorem nonnegative_affine_feasibility_method_zero :
    nonnegative_affine_feasibility_method A b x0 0 = x0 := by
  rfl

/-- One step of the nonnegative affine-feasibility sequence applies coordinatewise positive part
to the affine correction `x - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ x - b))`. -/
theorem nonnegative_affine_feasibility_method_succ (k : ℕ) :
    (nonnegative_affine_feasibility_method A b x0 (k + 1) : Fin n → ℝ) =
      ((nonnegative_affine_feasibility_method A b x0 k : Fin n → ℝ) -
        Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ
          (A *ᵥ (nonnegative_affine_feasibility_method A b x0 k : Fin n → ℝ) - b)))⁺ := by
  rfl

end
