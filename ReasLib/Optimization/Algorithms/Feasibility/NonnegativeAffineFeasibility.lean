/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Interval.Set.Defs

/-!
# Alternating projections for nonnegative affine feasibility

To seek a point satisfying `A x = b` and `x ≥ 0`, each iteration first projects
onto the affine constraint using the inverse of `A Aᵀ`, then projects onto the
nonnegative orthant by taking the coordinatewise positive part. The iterates are
indexed from zero and take values in the orthant.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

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
