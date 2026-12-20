/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-!
# Correction onto an affine system

When the row Gram matrix of a real matrix `A` is invertible, subtracting
`Aᵀ (A Aᵀ)⁻¹ (A x - b)` from `x` gives a solution of `A y = b`. The subtracted
vector is orthogonal to every displacement from the corrected point to another
solution.
-/

public section

open scoped Classical Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If the Gram matrix `A * Aᵀ` is invertible, the Gram-inverse correction of `x`
satisfies the affine equations `A y = b`. -/
lemma affine_correction_mulVec_eq
    (A : Matrix ι κ ℝ) (hAA : Invertible (A * Aᵀ)) (b : ι → ℝ) (x : κ → ℝ) :
    A *ᵥ (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) = b := by
  -- Solve the stationarity system by multiplying the residual with `A`.
  calc
    A *ᵥ (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) =
        A *ᵥ x - A *ᵥ (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) := by
          rw [Matrix.mulVec_sub]
    _ = A *ᵥ x - ((A * Aᵀ) *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) := by
          rw [Matrix.mulVec_mulVec]
    _ = A *ᵥ x - (A *ᵥ x - b) := by
          have hmul : A * Aᵀ * (A * Aᵀ)⁻¹ = (1 : Matrix ι ι ℝ) := by
            exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (A * Aᵀ)).mp
              (@isUnit_of_invertible _ _ (A * Aᵀ) hAA))
          rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    _ = b := by
          abel_nf

/-- For an invertible Gram matrix `A * Aᵀ`, the affine-correction residual lies
in the row space of `A` and is orthogonal to the displacement from the corrected
point to any solution of `A y = b`. -/
lemma affine_correction_residual_orthogonal_to_feasible_directions
    (A : Matrix ι κ ℝ) (hAA : Invertible (A * Aᵀ)) (b : ι → ℝ) (x y : κ → ℝ)
    (hy : A *ᵥ y = b) :
    dotProduct
      (y - (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))))
      (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) = 0 := by
  have hp : A *ᵥ (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) = b := by
    simpa using affine_correction_mulVec_eq A hAA b x
  -- Feasible displacements lie in `ker A`, while the residual is in `range Aᵀ`.
  calc
    dotProduct
        (y - (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))))
        (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) =
          (y - (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b)))) ᵥ* Aᵀ ⬝ᵥ
            (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b)) := by
            rw [Matrix.dotProduct_mulVec]
    _ = A *ᵥ (y - (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b)))) ⬝ᵥ
          (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b)) := by
            rw [Matrix.vecMul_transpose]
    _ = 0 := by
          have hker :
              A *ᵥ (y - (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b)))) = 0 := by
            rw [Matrix.mulVec_sub, hy, hp, sub_self]
          rw [hker]
          simp
