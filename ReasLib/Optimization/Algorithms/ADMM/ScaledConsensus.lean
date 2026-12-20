/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Residuals and support values for scaled consensus ADMM

For the consensus constraint `q = η`, the primal residual is `q - η`. The
two graph normals at an update are expressed using the previous scaled
multiplier and the old or new image vectors. In real coordinates, taking the
dot product of each normal with its new block vector gives the corresponding
support value.
-/

@[expose] public section

namespace ADMM.Scaled

universe u

/-- The primal residual `q k - η k` for two consensus sequences. -/
def residual {E : Type u} [AddGroup E] (q eta : ℕ → E) (k : ℕ) : E :=
  q k - eta k

/-- Evaluation formula for the scaled primal residual. -/
theorem residual_apply {E : Type u} [AddGroup E] (q eta : ℕ → E) (k : ℕ) :
    residual q eta k = q k - eta k := by
  rfl

/-- The first graph normal at the update producing step `k + 1`. -/
def firstNormal {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (q eta w : ℕ → E) (k : ℕ) : E :=
  eta k - γ • w k - q (k + 1)

/-- Evaluation formula for the first graph normal. -/
theorem firstNormal_apply {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (q eta w : ℕ → E) (k : ℕ) :
    firstNormal γ q eta w k = eta k - γ • w k - q (k + 1) := by
  rfl

/-- The second graph normal at the update producing step `k + 1`. -/
def secondNormal {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (q eta w : ℕ → E) (k : ℕ) : E :=
  γ • w k + residual q eta (k + 1)

/-- Evaluation formula for the second graph normal. -/
theorem secondNormal_apply {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (q eta w : ℕ → E) (k : ℕ) :
    secondNormal γ q eta w k = γ • w k + residual q eta (k + 1) := by
  rfl

/-- The support value of the first coordinate-space graph point at step `k + 1`. -/
def firstMargin {n : ℕ} (γ : ℝ) (q eta w : ℕ → Fin n → ℝ) (k : ℕ) : ℝ :=
  dotProduct (firstNormal γ q eta w k) (q (k + 1))

/-- Evaluation formula for the first support value. -/
theorem firstMargin_apply {n : ℕ} (γ : ℝ) (q eta w : ℕ → Fin n → ℝ) (k : ℕ) :
    firstMargin γ q eta w k = dotProduct (firstNormal γ q eta w k) (q (k + 1)) := by
  rfl

/-- The support value of the second coordinate-space graph point at step `k + 1`. -/
def secondMargin {n : ℕ} (γ : ℝ) (q eta w : ℕ → Fin n → ℝ) (k : ℕ) : ℝ :=
  dotProduct (secondNormal γ q eta w k) (eta (k + 1))

/-- Evaluation formula for the second support value. -/
theorem secondMargin_apply {n : ℕ} (γ : ℝ) (q eta w : ℕ → Fin n → ℝ) (k : ℕ) :
    secondMargin γ q eta w k =
      dotProduct (secondNormal γ q eta w k) (eta (k + 1)) := by
  rfl

end ADMM.Scaled
