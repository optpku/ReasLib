/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Entry ratios of real two-by-two matrices

The ratio of the lower-left entry to the upper-left entry is invariant under
multiplication of the matrix by a nonzero scalar. The identity uses Lean's total
division and also applies when the upper-left entry vanishes. Consequently, the
ratio for a product is invariant under independent sign choices for its factors.
-/

public section

noncomputable section

namespace Matrix

/-- A nonzero real scalar leaves the lower-left to upper-left entry ratio of a planar
matrix unchanged, including when the denominator is zero. -/
theorem entryRatio_smul
    (σ : ℝ) (hσ : σ ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (σ • M) 1 0 / (σ • M) 0 0 = M 1 0 / M 0 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hσ

/-- Independent sign choices for two real planar matrices preserve the lower-left to upper-
left entry ratio of their product. -/
theorem mul_entryRatio_of_sign
    {R₁ R₂ F₁ F₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : R₁ = F₁ ∨ R₁ = -F₁)
    (h₂ : R₂ = F₂ ∨ R₂ = -F₂) :
    (R₁ * R₂) 1 0 / (R₁ * R₂) 0 0 =
      (F₁ * F₂) 1 0 / (F₁ * F₂) 0 0 := by
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · rw [h₁, h₂]
    · rw [h₁, h₂]
      have hprod : F₁ * -F₂ = (-1 : ℝ) • (F₁ * F₂) := by
        ext i j
        simp [Matrix.smul_apply]
      rw [hprod]
      have hneg : (-1 : ℝ) ≠ 0 := by norm_num
      exact entryRatio_smul (-1) hneg (F₁ * F₂)
  · rcases h₂ with h₂ | h₂
    · rw [h₁, h₂]
      have hprod : -F₁ * F₂ = (-1 : ℝ) • (F₁ * F₂) := by
        ext i j
        simp [Matrix.smul_apply]
      rw [hprod]
      have hneg : (-1 : ℝ) ≠ 0 := by norm_num
      exact entryRatio_smul (-1) hneg (F₁ * F₂)
    · rw [h₁, h₂]
      simp only [Matrix.neg_mul, Matrix.mul_neg]
      simp

end Matrix
