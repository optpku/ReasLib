/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal projection onto a line

For finite real coordinate vectors, the squared distance from `x` to any
multiple of a nonzero vector `r` is bounded below by the squared orthogonal
residual. The residual is obtained by subtracting
`(dotProduct r x / dotProduct r r) • r` from `x`. Its squared length plus the
squared length of the projection is the squared length of `x`.
-/

open scoped BigOperators Matrix

public section

/-- Removing any multiple of a vector `r` of nonzero squared length leaves at least
the squared norm of the orthogonal residual of `x` from the line spanned by `r`. -/
lemma dotProduct_sub_smul_self_ge_projection
    {ι : Type*} [Fintype ι] {r x : ι → ℝ} (hrr : dotProduct r r ≠ 0) (α : ℝ) :
    dotProduct x x - (dotProduct r x)^2 / dotProduct r r ≤
      dotProduct (x - α • r) (x - α • r) := by
  have hrr_nonneg : 0 ≤ dotProduct r r := dotProduct_self_nonneg r
  have hExpand :
      dotProduct (x - α • r) (x - α • r) =
        dotProduct x x - 2 * α * dotProduct r x + α ^ (2 : ℕ) * dotProduct r r := by
    -- Expand the quadratic form of the shifted vector and collect the mixed terms.
    simp [dotProduct_sub, dotProduct_smul, dotProduct_comm]
    ring
  have hSquare :
      dotProduct (x - α • r) (x - α • r) - (dotProduct x x - (dotProduct r x)^2 / dotProduct r r) =
        (α * dotProduct r r - dotProduct r x) ^ (2 : ℕ) / dotProduct r r := by
    rw [hExpand]
    field_simp [hrr]
    ring
  have hNonneg :
      0 ≤ dotProduct (x - α • r) (x - α • r) - (dotProduct x x - (dotProduct r x)^2 / dotProduct r r) := by
    rw [hSquare]
    exact div_nonneg (sq_nonneg _) hrr_nonneg
  nlinarith

/-- The squared length of `x` splits into the squared orthogonal residual and the
projection energy onto the line spanned by a vector `r` of nonzero squared length. -/
theorem dotProduct_projection_split
    {ι : Type*} [Fintype ι] {r x : ι → ℝ} (hrr : dotProduct r r ≠ 0) :
    let β := (dotProduct r x)^2 / dotProduct r r
    let z := x - (dotProduct r x / dotProduct r r) • r
    dotProduct z z + β = dotProduct x x := by
  dsimp
  -- Expand the projector residual and then clear the denominator `dotProduct r r`.
  simp [dotProduct_sub, dotProduct_smul, dotProduct_comm]
  field_simp [hrr]
  ring
