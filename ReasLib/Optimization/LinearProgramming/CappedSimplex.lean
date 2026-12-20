/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming.Duality
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear programming over a capped simplex

The feasible vectors have total mass one and satisfy `0 ≤ y j ≤ x j` for
each coordinate. This module represents these constraints as matrix
inequalities by splitting the mass equality into two inequalities.

The dual has a free multiplier for the mass equality and nonnegative
multipliers for the coordinate caps. The module transfers feasibility and
objective values between this dual and the matrix dual. For a nonempty
capped simplex, a minimizing dual pair has a feasible primal vector
attaining the same objective value.
-/

public section

open scoped BigOperators Matrix

noncomputable section

namespace CappedSimplexLP

variable {n : ℕ}

/-- A capped unit-simplex LP uses two split row-sum
constraints, the linking inequalities `y_j ≤ x_j`, and the nonnegativity rows `-y_j ≤ 0`. -/
private abbrev openingRowConstraint (n : ℕ) := (Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin n)

/-- The four constraint blocks are reindexed by `Fin ((1 + 1) + (n + n))`. -/
private abbrev openingRowConstraintEquiv :
    openingRowConstraint n ≃ Fin ((1 + 1) + (n + n)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- The `∑_j y_j ≤ 1` row in the row LP. -/
private def openingRowSumUpper : openingRowConstraint n :=
  Sum.inl (Sum.inl 0)

/-- The `-∑_j y_j ≤ -1` row in the row LP. -/
private def openingRowSumLower : openingRowConstraint n :=
  Sum.inl (Sum.inr 0)

/-- The row `y_j ≤ x_j` attached to coordinate `j`. -/
private def openingRowLink (j : Fin n) : openingRowConstraint n :=
  Sum.inr (Sum.inl j)

/-- The row `-y_j ≤ 0` encoding nonnegativity of coordinate `j`. -/
private def openingRowNonneg (j : Fin n) : openingRowConstraint n :=
  Sum.inr (Sum.inr j)

/-- The coefficient matrix of the capped unit-simplex primal LP. -/
private def openingRowPrimalMatrix :
    Matrix (openingRowConstraint n) (Fin n) ℝ :=
  fun row col ↦
    match row with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr _) => -1
    | Sum.inr (Sum.inl j) => if j = col then 1 else 0
    | Sum.inr (Sum.inr j) => if j = col then -1 else 0

/-- The right-hand side of the capped unit-simplex primal LP at cap vector `x`. -/
private def openingRowPrimalRhs
    (x : Fin n → ℝ) : openingRowConstraint n → ℝ :=
  fun row ↦
    match row with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr _) => -1
    | Sum.inr (Sum.inl j) => x j
    | Sum.inr (Sum.inr _) => 0

/-- The finite row matrix for the capped unit simplex, with split mass, upper cap and nonnegativity rows. -/
def primalMatrix :
    Matrix (Fin ((1 + 1) + (n + n))) (Fin n) ℝ :=
  (openingRowPrimalMatrix (n := n)).submatrix openingRowConstraintEquiv.symm (Equiv.refl _)

/-- The finite right-hand side for the capped unit simplex with coordinate caps `x`. -/
def primalRhs
    (x : Fin n → ℝ) : Fin ((1 + 1) + (n + n)) → ℝ :=
  openingRowPrimalRhs (n := n) x ∘ openingRowConstraintEquiv.symm

/-- A dual pair for a capped unit-simplex LP consists of
nonnegative linking multipliers `u` and a free scalar `v` with `r_j ≤ v + u_j`. -/
@[expose] def IsDualFeasible
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) : Prop :=
  (∀ j, 0 ≤ u j) ∧
    (∀ j, r j ≤ v + u j)

/-- The row dual objective is `v + ∑_j u_j x_j`. -/
@[expose] def dualObjective
    (x : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) : ℝ :=
  v + ∑ j, u j * x j

/-- Split `v` into nonnegative parts to obtain a generic LP dual vector
for the row LP. -/
private def openingRowLinearDualOfSource
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) : openingRowConstraint n → ℝ :=
  fun row ↦
    match row with
    | Sum.inl (Sum.inl _) => max v 0
    | Sum.inl (Sum.inr _) => max (-v) 0
    | Sum.inr (Sum.inl j) => u j
    | Sum.inr (Sum.inr j) => v + u j - r j

/-- The row dual witness reindexed to the `Fin` row type used by
the matrix LP. -/
def toLinearDual
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) : Fin ((1 + 1) + (n + n)) → ℝ :=
  openingRowLinearDualOfSource (n := n) r u v ∘ openingRowConstraintEquiv.symm

/-- Recover the row linking multipliers from a generic LP dual
vector. -/
def linkingMultipliers
    (w : Fin ((1 + 1) + (n + n)) → ℝ) : Fin n → ℝ :=
  fun j ↦ w (openingRowConstraintEquiv (openingRowLink j))

/-- Recover the free row scalar from the split row-sum
multipliers of a generic LP dual vector. -/
def freeMultiplier
    (w : Fin ((1 + 1) + (n + n)) → ℝ) : ℝ :=
  w (openingRowConstraintEquiv openingRowSumUpper) -
    w (openingRowConstraintEquiv openingRowSumLower)

/-- The transported row-sum upper constraint evaluates to `∑_j y_j`. -/
private lemma openingRowPrimalMatrixFin_mulVec_sumUpper
    (y : Fin n → ℝ) :
    (primalMatrix (n := n) *ᵥ y)
        (openingRowConstraintEquiv (openingRowSumUpper (n := n))) =
      ∑ j, y j := by
  let Araw : Matrix (openingRowConstraint n) (Fin n) ℝ := openingRowPrimalMatrix (n := n)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw y openingRowConstraintEquiv.symm (Equiv.refl _)
  have hEq :
      (primalMatrix (n := n) *ᵥ y)
          (openingRowConstraintEquiv (openingRowSumUpper (n := n))) =
        (Araw *ᵥ y) (openingRowSumUpper (n := n)) := by
    simpa [primalMatrix, Araw] using
      congrFun hmul (openingRowConstraintEquiv (openingRowSumUpper (n := n)))
  rw [hEq]
  -- The upper row contains only `1`s, so its matrix product is the row sum.
  simp [Araw, openingRowPrimalMatrix, Matrix.mulVec, dotProduct, openingRowSumUpper]

/-- The transported row-sum lower constraint evaluates to `-∑_j y_j`.
-/
private lemma openingRowPrimalMatrixFin_mulVec_sumLower
    (y : Fin n → ℝ) :
    (primalMatrix (n := n) *ᵥ y)
        (openingRowConstraintEquiv (openingRowSumLower (n := n))) =
      -∑ j, y j := by
  let Araw : Matrix (openingRowConstraint n) (Fin n) ℝ := openingRowPrimalMatrix (n := n)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw y openingRowConstraintEquiv.symm (Equiv.refl _)
  have hEq :
      (primalMatrix (n := n) *ᵥ y)
          (openingRowConstraintEquiv (openingRowSumLower (n := n))) =
        (Araw *ᵥ y) (openingRowSumLower (n := n)) := by
    simpa [primalMatrix, Araw] using
      congrFun hmul (openingRowConstraintEquiv (openingRowSumLower (n := n)))
  rw [hEq]
  -- The lower row contains only `-1`s, so its matrix product is the negated row sum.
  simp [Araw, openingRowPrimalMatrix, Matrix.mulVec, dotProduct, openingRowSumLower]

/-- The transported linking row for `j` evaluates to `y_j`. -/
private lemma openingRowPrimalMatrixFin_mulVec_link
    (y : Fin n → ℝ)
    (j : Fin n) :
    (primalMatrix (n := n) *ᵥ y)
        (openingRowConstraintEquiv (openingRowLink (n := n) j)) =
      y j := by
  let Araw : Matrix (openingRowConstraint n) (Fin n) ℝ := openingRowPrimalMatrix (n := n)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw y openingRowConstraintEquiv.symm (Equiv.refl _)
  have hEq :
      (primalMatrix (n := n) *ᵥ y)
          (openingRowConstraintEquiv (openingRowLink (n := n) j)) =
        (Araw *ᵥ y) (openingRowLink (n := n) j) := by
    simpa [primalMatrix, Araw] using
      congrFun hmul (openingRowConstraintEquiv (openingRowLink (n := n) j))
  rw [hEq]
  -- Only the `j`-th coordinate survives in the transported linking row.
  simp [Araw, openingRowPrimalMatrix, Matrix.mulVec, dotProduct, openingRowLink]

/-- The transported nonnegativity row for `j` evaluates to `-y_j`. -/
private lemma openingRowPrimalMatrixFin_mulVec_nonneg
    (y : Fin n → ℝ)
    (j : Fin n) :
    (primalMatrix (n := n) *ᵥ y)
        (openingRowConstraintEquiv (openingRowNonneg (n := n) j)) =
      -y j := by
  let Araw : Matrix (openingRowConstraint n) (Fin n) ℝ := openingRowPrimalMatrix (n := n)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw y openingRowConstraintEquiv.symm (Equiv.refl _)
  have hEq :
      (primalMatrix (n := n) *ᵥ y)
          (openingRowConstraintEquiv (openingRowNonneg (n := n) j)) =
        (Araw *ᵥ y) (openingRowNonneg (n := n) j) := by
    simpa [primalMatrix, Araw] using
      congrFun hmul (openingRowConstraintEquiv (openingRowNonneg (n := n) j))
  rw [hEq]
  -- Only the `-y_j` entry survives in the transported nonnegativity row.
  simp [Araw, openingRowPrimalMatrix, Matrix.mulVec, dotProduct, openingRowNonneg]

/-- The transported row-sum upper right-hand side is `1`. -/
private lemma openingRowPrimalRhsFin_sumUpper
    (x : Fin n → ℝ) :
    primalRhs (n := n) x
      (openingRowConstraintEquiv (openingRowSumUpper (n := n))) = 1 := by
  simp only [primalRhs, Function.comp_apply, Equiv.symm_apply_apply, openingRowSumUpper,
    openingRowPrimalRhs]

/-- The transported row-sum lower right-hand side is `-1`. -/
private lemma openingRowPrimalRhsFin_sumLower
    (x : Fin n → ℝ) :
    primalRhs (n := n) x
      (openingRowConstraintEquiv (openingRowSumLower (n := n))) = -1 := by
  simp only [primalRhs, Function.comp_apply, Equiv.symm_apply_apply, openingRowSumLower,
    openingRowPrimalRhs]

/-- The transported linking right-hand side at row `j` is `x_j`. -/
private lemma openingRowPrimalRhsFin_link
    (x : Fin n → ℝ)
    (j : Fin n) :
    primalRhs (n := n) x
      (openingRowConstraintEquiv (openingRowLink (n := n) j)) = x j := by
  simp only [primalRhs, Function.comp_apply, Equiv.symm_apply_apply, openingRowLink,
    openingRowPrimalRhs]

/-- The transported nonnegativity right-hand side at row `j` is `0`. -/
private lemma openingRowPrimalRhsFin_nonneg
    (x : Fin n → ℝ)
    (j : Fin n) :
    primalRhs (n := n) x
      (openingRowConstraintEquiv (openingRowNonneg (n := n) j)) = 0 := by
  simpa [primalRhs, openingRowPrimalRhs, openingRowNonneg] using
    congrArg (openingRowPrimalRhs (n := n) x)
      (openingRowConstraintEquiv.symm_apply_apply (openingRowNonneg (n := n) j))

/-- Evaluating the transported dual row equation at column `j` gives the
expression `v⁺ - v⁻ + u_j - s_j`. -/
private lemma openingRowPrimalMatrixFin_vecMul_link
    (w : Fin ((1 + 1) + (n + n)) → ℝ)
    (j : Fin n) :
    (w ᵥ* primalMatrix (n := n)) j =
      w (openingRowConstraintEquiv (openingRowSumUpper (n := n))) -
        w (openingRowConstraintEquiv (openingRowSumLower (n := n))) +
          w (openingRowConstraintEquiv (openingRowLink (n := n) j)) -
            w (openingRowConstraintEquiv (openingRowNonneg (n := n) j)) := by
  let Araw : Matrix (openingRowConstraint n) (Fin n) ℝ := openingRowPrimalMatrix (n := n)
  have hvec :=
    Matrix.submatrix_vecMul_equiv Araw w openingRowConstraintEquiv.symm (Equiv.refl _)
  have hEq :
      (w ᵥ* primalMatrix (n := n)) j =
        ((w ∘ openingRowConstraintEquiv) ᵥ* Araw) j := by
    simpa [primalMatrix, Araw] using congrFun hvec j
  rw [hEq, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- Split the transported row sum into the four native row blocks and collapse the selector rows.
  simp [Araw, openingRowPrimalMatrix, openingRowConstraintEquiv, openingRowSumUpper,
    openingRowSumLower, openingRowLink, openingRowNonneg]
  ring

/-- The transported split upper multiplier recovers `max v 0`. -/
private lemma openingRowLinearDualOfSourceFin_sumUpper
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) :
    toLinearDual (n := n) r u v
      (openingRowConstraintEquiv (openingRowSumUpper (n := n))) = max v 0 := by
  simp only [toLinearDual, Function.comp_apply, Equiv.symm_apply_apply, openingRowSumUpper,
    openingRowLinearDualOfSource]

/-- The transported split lower multiplier recovers `max (-v) 0`. -/
private lemma openingRowLinearDualOfSourceFin_sumLower
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) :
    toLinearDual (n := n) r u v
      (openingRowConstraintEquiv (openingRowSumLower (n := n))) = max (-v) 0 := by
  simp only [toLinearDual, Function.comp_apply, Equiv.symm_apply_apply, openingRowSumLower,
    openingRowLinearDualOfSource]

/-- The transported linking multiplier at row `j` is `u_j`. -/
private lemma openingRowLinearDualOfSourceFin_link
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ)
    (j : Fin n) :
    toLinearDual (n := n) r u v
      (openingRowConstraintEquiv (openingRowLink (n := n) j)) = u j := by
  simp only [toLinearDual, Function.comp_apply, Equiv.symm_apply_apply, openingRowLink,
    openingRowLinearDualOfSource]

/-- The transported slack multiplier at row `j` is `v + u_j - r_j`. -/
private lemma openingRowLinearDualOfSourceFin_nonneg
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ)
    (j : Fin n) :
    toLinearDual (n := n) r u v
      (openingRowConstraintEquiv (openingRowNonneg (n := n) j)) = v + u j - r j := by
  simpa [toLinearDual, openingRowLinearDualOfSource, openingRowNonneg] using
    congrArg (openingRowLinearDualOfSource (n := n) r u v)
      (openingRowConstraintEquiv.symm_apply_apply (openingRowNonneg (n := n) j))

/-- Membership in the generic row primal region is exactly the
capped unit-mass system `∑_j y_j = 1`, `0 ≤ y_j`, and `y_j ≤ x_j`. -/
lemma mem_primalFeasible_iff
    {x : Fin n → ℝ}
    {y : Fin n → ℝ} :
    y ∈ primal_feasible_region (primalMatrix (n := n)) (primalRhs x) ↔
      (∑ j, y j = 1) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ j, y j ≤ x j) := by
  rw [mem_primal_feasible_region_iff]
  constructor
  · intro hy
    refine ⟨?_, ?_, ?_⟩
    · have hUpper := hy (openingRowConstraintEquiv (openingRowSumUpper (n := n)))
      have hLower := hy (openingRowConstraintEquiv (openingRowSumLower (n := n)))
      rw [openingRowPrimalMatrixFin_mulVec_sumUpper] at hUpper
      rw [openingRowPrimalMatrixFin_mulVec_sumLower] at hLower
      rw [openingRowPrimalRhsFin_sumUpper] at hUpper
      rw [openingRowPrimalRhsFin_sumLower] at hLower
      -- The split `≤ 1` and `≥ 1` rows force the equality `∑_j y_j = 1`.
      linarith
    · intro j
      have hNonneg := hy (openingRowConstraintEquiv (openingRowNonneg (n := n) j))
      rw [openingRowPrimalMatrixFin_mulVec_nonneg] at hNonneg
      rw [openingRowPrimalRhsFin_nonneg] at hNonneg
      linarith
    · intro j
      have hLink := hy (openingRowConstraintEquiv (openingRowLink (n := n) j))
      rw [openingRowPrimalMatrixFin_mulVec_link] at hLink
      rw [openingRowPrimalRhsFin_link] at hLink
      exact hLink
  · rintro ⟨hSum, hNonneg, hLink⟩ row
    cases hsplit : openingRowConstraintEquiv.symm row with
      | inl s =>
          cases s with
          | inl u =>
              fin_cases u
              have hr : row = openingRowConstraintEquiv (openingRowSumUpper (n := n)) := by
                exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                  (congrArg openingRowConstraintEquiv hsplit)
              rw [hr, openingRowPrimalMatrixFin_mulVec_sumUpper, openingRowPrimalRhsFin_sumUpper]
              exact le_of_eq hSum
          | inr u =>
              fin_cases u
              have hr : row = openingRowConstraintEquiv (openingRowSumLower (n := n)) := by
                exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                  (congrArg openingRowConstraintEquiv hsplit)
              rw [hr, openingRowPrimalMatrixFin_mulVec_sumLower, openingRowPrimalRhsFin_sumLower]
              have hLower : -(∑ j, y j) ≤ (-1 : ℝ) := by
                linarith [hSum]
              exact hLower
      | inr s =>
          cases s with
          | inl j =>
              have hr : row = openingRowConstraintEquiv (openingRowLink (n := n) j) := by
                exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                  (congrArg openingRowConstraintEquiv hsplit)
              rw [hr, openingRowPrimalMatrixFin_mulVec_link, openingRowPrimalRhsFin_link]
              exact hLink j
          | inr j =>
              have hr : row = openingRowConstraintEquiv (openingRowNonneg (n := n) j) := by
                exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                  (congrArg openingRowConstraintEquiv hsplit)
              rw [hr, openingRowPrimalMatrixFin_mulVec_nonneg, openingRowPrimalRhsFin_nonneg]
              have hNeg : -y j ≤ (0 : ℝ) := by
                linarith [hNonneg j]
              exact hNeg

/-- Any feasible row dual pair yields a generic LP dual witness
for the row LP. -/
lemma toLinearDual_feasible
    (r : Fin n → ℝ)
    {u : Fin n → ℝ}
    {v : ℝ}
    (huv : IsDualFeasible r u v) :
    toLinearDual (n := n) r u v ∈
      dual_feasible_region (primalMatrix (n := n)) r := by
  rcases huv with ⟨huNonneg, hcover⟩
  rw [mem_dual_feasible_region_iff]
  refine ⟨?_, ?_⟩
  · ext j
    -- Evaluate the transported dual row equation at column `j` and collapse the split `v` parts.
    rw [openingRowPrimalMatrixFin_vecMul_link]
    rw [openingRowLinearDualOfSourceFin_sumUpper, openingRowLinearDualOfSourceFin_sumLower,
      openingRowLinearDualOfSourceFin_link, openingRowLinearDualOfSourceFin_nonneg]
    rw [max_zero_sub_max_neg_zero_eq_self]
    ring
  · intro row
    cases hsplit : openingRowConstraintEquiv.symm row with
      | inl s =>
          cases s with
          | inl u0 =>
              fin_cases u0
              -- The positive part `max v 0` is nonnegative.
              rw [show row = openingRowConstraintEquiv (openingRowSumUpper (n := n)) by
                    exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                      (congrArg openingRowConstraintEquiv hsplit)]
              rw [openingRowLinearDualOfSourceFin_sumUpper]
              exact le_max_right v 0
          | inr u0 =>
              fin_cases u0
              -- The negative part `max (-v) 0` is also nonnegative.
              rw [show row = openingRowConstraintEquiv (openingRowSumLower (n := n)) by
                    exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                      (congrArg openingRowConstraintEquiv hsplit)]
              rw [openingRowLinearDualOfSourceFin_sumLower]
              exact le_max_right (-v) 0
      | inr s =>
          cases s with
          | inl j =>
              -- The transported linking block inherits nonnegativity from the
              -- linking multiplier `u`.
              rw [show row = openingRowConstraintEquiv (openingRowLink (n := n) j) by
                    exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                      (congrArg openingRowConstraintEquiv hsplit)]
              rw [openingRowLinearDualOfSourceFin_link]
              exact huNonneg j
          | inr j =>
              -- The slack block is exactly `v + u_j - r_j`, which is
              -- nonnegative by row feasibility.
              have hslack : 0 ≤ v + u j - r j := by
                linarith [hcover j]
              rw [show row = openingRowConstraintEquiv (openingRowNonneg (n := n) j) by
                    exact (openingRowConstraintEquiv.apply_symm_apply row).symm.trans
                      (congrArg openingRowConstraintEquiv hsplit)]
              rw [openingRowLinearDualOfSourceFin_nonneg]
              exact hslack

/-- The generic LP dual objective of the lifted row witness is exactly
the row dual objective. -/
lemma toLinearDual_objective
    {x : Fin n → ℝ}
    (r : Fin n → ℝ)
    (u : Fin n → ℝ)
    (v : ℝ) :
    (toLinearDual (n := n) r u v) ⬝ᵥ primalRhs x =
      dualObjective x u v := by
  rw [dotProduct]
  calc
    ∑ row : Fin ((1 + 1) + (n + n)),
        toLinearDual (n := n) r u v row * primalRhs x row
        =
          ∑ row : openingRowConstraint n,
            openingRowLinearDualOfSource (n := n) r u v row * openingRowPrimalRhs x row := by
              symm
              exact Fintype.sum_equiv openingRowConstraintEquiv _ _ fun row ↦ by
                simp only [toLinearDual, primalRhs, Function.comp_apply, Equiv.symm_apply_apply]
    _ = dualObjective x u v := by
      -- Reindex to the four native row blocks and simplify the split objective once.
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [openingRowLinearDualOfSource, openingRowPrimalRhs, dualObjective]
      have hsplitV : max v 0 + -max (-v) 0 = v := by
        simpa [sub_eq_add_neg] using max_zero_sub_max_neg_zero_eq_self v
      rw [hsplitV]

/-- Every generic LP dual witness for the row LP transports back to a
feasible row pair. -/
lemma recoveredDual_feasible
    {r : Fin n → ℝ}
    {w : Fin ((1 + 1) + (n + n)) → ℝ}
    (hw : w ∈ dual_feasible_region (primalMatrix (n := n)) r) :
    IsDualFeasible r
      (linkingMultipliers (n := n) w)
      (freeMultiplier (n := n) w) := by
  rcases (mem_dual_feasible_region_iff
      (primalMatrix (n := n)) r w).mp hw with ⟨hwEq, hwNonneg⟩
  refine ⟨?_, ?_⟩
  · intro j
    -- The recovered linking multiplier is read directly from the transported linking block.
    simpa [linkingMultipliers] using
      hwNonneg (openingRowConstraintEquiv (openingRowLink (n := n) j))
  · intro j
    have hEqj := congrFun hwEq j
    rw [openingRowPrimalMatrixFin_vecMul_link] at hEqj
    have hSlack :
        0 ≤ w (openingRowConstraintEquiv (openingRowNonneg (n := n) j)) := by
      exact hwNonneg (openingRowConstraintEquiv (openingRowNonneg (n := n) j))
    have hUpper :
        r j ≤
          w (openingRowConstraintEquiv (openingRowSumUpper (n := n))) -
            w (openingRowConstraintEquiv (openingRowSumLower (n := n))) +
              w (openingRowConstraintEquiv (openingRowLink (n := n) j)) := by
      linarith [hEqj, hSlack]
    -- The nonnegativity of the slack block converts the equality into the covering inequality.
    simpa [freeMultiplier, linkingMultipliers, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm] using hUpper

/-- The row objective recovered from a generic LP dual witness
matches the matrix LP dual objective. -/
lemma recoveredDual_objective
    {x : Fin n → ℝ}
    (w : Fin ((1 + 1) + (n + n)) → ℝ) :
    dualObjective x
      (linkingMultipliers (n := n) w)
      (freeMultiplier (n := n) w) =
      w ⬝ᵥ primalRhs x := by
  simp only [dualObjective, linkingMultipliers,
    freeMultiplier, dotProduct, Nat.reduceAdd]
  calc
    w (openingRowConstraintEquiv (openingRowSumUpper (n := n))) -
        w (openingRowConstraintEquiv (openingRowSumLower (n := n))) +
          ∑ j : Fin n, w (openingRowConstraintEquiv (openingRowLink (n := n) j)) * x j
        =
          ∑ row : openingRowConstraint n, w (openingRowConstraintEquiv row) *
            openingRowPrimalRhs x row := by
              rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
              simp [openingRowPrimalRhs, openingRowSumUpper, openingRowSumLower, openingRowLink]
              ring
    _ = ∑ row : Fin ((1 + 1) + (n + n)), w row * primalRhs x row := by
          exact Fintype.sum_equiv openingRowConstraintEquiv _ _ fun row ↦ by
            simp only [primalRhs, Function.comp_apply, Equiv.symm_apply_apply]

/-- For a nonempty capped unit simplex, every feasible minimizing dual pair has a
feasible primal point with the same objective value. -/
lemma exists_primal_eq_dualObjective_of_optimal
    {x : Fin n → ℝ}
    (hPrimal : ∃ y : Fin n → ℝ,
      (∑ j, y j = 1) ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, y j ≤ x j))
    (r : Fin n → ℝ)
    {u : Fin n → ℝ}
    {v : ℝ}
    (hOptimal :
      ∀ {uRow : Fin n → ℝ} {vRow : ℝ},
        IsDualFeasible r uRow vRow →
          dualObjective x u v ≤ dualObjective x uRow vRow)
    (hFeasible : IsDualFeasible r u v) :
    ∃ y : Fin n → ℝ,
      (∑ j, y j = 1) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ j, y j ≤ x j) ∧
        (∑ j, r j * y j = dualObjective x u v) := by
  have hPrimalNonempty :
      Set.Nonempty
        (primal_feasible_region (primalMatrix (n := n)) (primalRhs x)) :=
    by
      obtain ⟨y, hy⟩ := hPrimal
      exact ⟨y, mem_primalFeasible_iff.mpr hy⟩
  have hDualNonempty :
      Set.Nonempty
        (dual_feasible_region (primalMatrix (n := n)) r) := by
      exact ⟨toLinearDual (n := n) r u v,
        toLinearDual_feasible (n := n) r hFeasible⟩
  rcases exists_optimal_primal_dual_pair
      (primalMatrix (n := n))
      (primalRhs x)
      r
      hPrimalNonempty
      hDualNonempty with
    ⟨yStar, hyStar, wStar, hwStar, hStrong, _, _⟩
  have hRecoveredFeasible :
      IsDualFeasible r
        (linkingMultipliers (n := n) wStar)
        (freeMultiplier (n := n) wStar) :=
    recoveredDual_feasible (n := n) hwStar
  have hUpper :
      dualObjective x u v ≤
        dualObjective x
          (linkingMultipliers (n := n) wStar)
          (freeMultiplier (n := n) wStar) :=
    hOptimal hRecoveredFeasible
  have hLower :
      dualObjective x
          (linkingMultipliers (n := n) wStar)
          (freeMultiplier (n := n) wStar) ≤
        dualObjective x u v := by
    have hwGiven :
        toLinearDual (n := n) r u v ∈
          dual_feasible_region (primalMatrix (n := n)) r :=
      toLinearDual_feasible (n := n) r hFeasible
    have hLeastValue :
        wStar ⬝ᵥ primalRhs x ≤
          (toLinearDual (n := n) r u v) ⬝ᵥ primalRhs x :=
      by
        rw [← hStrong]
        exact LinearProgramming.weak_duality_feasible_pair _ _ _ hyStar hwGiven
    calc
      dualObjective x
          (linkingMultipliers (n := n) wStar)
          (freeMultiplier (n := n) wStar)
          = wStar ⬝ᵥ primalRhs x :=
            recoveredDual_objective (n := n) (x := x) wStar
      _ ≤ (toLinearDual (n := n) r u v) ⬝ᵥ primalRhs x :=
            hLeastValue
      _ = dualObjective x u v :=
            toLinearDual_objective (n := n) (x := x) r u v
  have hDualEq :
      dualObjective x
          (linkingMultipliers (n := n) wStar)
          (freeMultiplier (n := n) wStar) =
        dualObjective x u v :=
    le_antisymm hLower hUpper
  rcases (mem_primalFeasible_iff (n := n) (x := x) (y := yStar)).mp hyStar with
    ⟨hSumStar, hNonnegStar, hLinkStar⟩
  refine ⟨yStar, hSumStar, hNonnegStar, hLinkStar, ?_⟩
  calc
    ∑ j, r j * yStar j = wStar ⬝ᵥ primalRhs x := by
      simpa [dotProduct] using hStrong
    _ = dualObjective x
          (linkingMultipliers (n := n) wStar)
          (freeMultiplier (n := n) wStar) := by
            symm
            exact recoveredDual_objective (n := n) (x := x) wStar
    _ = dualObjective x u v := hDualEq

/-- The capped unit simplex consists of nonnegative rows of mass one with coordinate caps `x`. -/
@[expose] def feasibleSet
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {yi |
    (∑ j, yi j = 1) ∧
      (∀ j, yi j ≤ x j) ∧
      ∀ j, 0 ≤ yi j}

/-- Membership in `feasibleSet x` means
precisely that the row vector sums to `1`, respects the opening bounds `x`, and is nonnegative. -/
theorem mem_feasibleSet_iff
    {x : Fin n → ℝ}
    {yi : Fin n → ℝ} :
    yi ∈ feasibleSet x ↔
      (∑ j, yi j = 1) ∧
        (∀ j, yi j ≤ x j) ∧
        ∀ j, 0 ≤ yi j :=
  Iff.rfl

/-- The coordinate-level capped simplex is the feasible region of its matrix LP. -/
theorem feasibleSet_eq_primalFeasibleRegion (x : Fin n → ℝ) :
    feasibleSet x = primal_feasible_region (primalMatrix (n := n)) (primalRhs x) := by
  ext y
  rw [mem_feasibleSet_iff, mem_primalFeasible_iff]
  exact ⟨fun ⟨hsum, hcap, hnonneg⟩ ↦ ⟨hsum, hnonneg, hcap⟩,
    fun ⟨hsum, hnonneg, hcap⟩ ↦ ⟨hsum, hcap, hnonneg⟩⟩

end CappedSimplexLP
