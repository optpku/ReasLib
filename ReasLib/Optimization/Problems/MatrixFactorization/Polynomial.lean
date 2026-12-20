/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.MatrixFactorization
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Operations

/-!
# Polynomial representation of the Frobenius loss

The factorization loss is half the sum of squared entrywise residuals. Taking
separate variables for the entries of each factor gives a multivariate
polynomial with that loss as its evaluation. The graph is the zero set of the
polynomial minus a new output variable, which proves semialgebraicity.
-/

public section

open MvPolynomial (C eval rename)
open scoped BigOperators

universe u v w

variable {m : Type u} {r : Type v} {n : Type w}
variable [Fintype m] [Fintype r] [Fintype n]

/-- The sum-of-squares polynomial for the loss, with variables for both factors' entries. -/
@[expose] noncomputable def NMF.lossPolynomial (A : Matrix m n ℝ) :
    MvPolynomial (Sum (m × r) (r × n)) ℝ :=
  C (1 / 2 : ℝ) * ∑ row, ∑ col,
    (C (A row col) - ∑ inner,
      MvPolynomial.X (Sum.inl (row, inner)) * MvPolynomial.X (Sum.inr (inner, col))) ^ 2

/-- Evaluating the joint polynomial on the factor entries gives
the half-squared Frobenius loss. -/
theorem NMF.lossPolynomial_eval (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    eval (Sum.elim (fun ij ↦ X ij.1 ij.2) (fun ij ↦ Y ij.1 ij.2)) (lossPolynomial A) =
      loss A X Y := by
  -- Both sides are the same sum of squared entrywise residuals.
  simp only [lossPolynomial, NMF.loss, Matrix.frobeniusLoss_eq_sum,
    map_mul, map_sum, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply]

/-- Decoding the coordinates of both factors gives the
same loss as evaluating the joint polynomial on those coordinates. -/
private lemma NMF.eval_lossPolynomial (A : Matrix m n ℝ) (entries : Sum (m × r) (r × n) → ℝ) :
    eval entries (lossPolynomial A) =
      loss A (Matrix.of (fun row inner ↦ entries (Sum.inl (row, inner))))
        (Matrix.of (fun inner col ↦ entries (Sum.inr (inner, col)))) := by
  -- Repacking the decoded matrices recovers every original coordinate.
  have pack : Sum.elim (fun ij : m × r ↦ entries (Sum.inl (ij.1, ij.2)))
      (fun ij : r × n ↦ entries (Sum.inr (ij.1, ij.2))) = entries := by
    funext index
    cases index
    · rfl
    · rfl
  rw [← lossPolynomial_eval]
  exact congrArg (fun coordinates ↦ eval coordinates (lossPolynomial A)) pack.symm

/-- The half-squared Frobenius loss is semialgebraic as a
function of the entries of both factors. -/
theorem NMF.loss_isSemialgebraic (A : Matrix m n ℝ) :
    Function.isSemialgebraic (fun entries : Sum (m × r) (r × n) → ℝ ↦
      (loss A (Matrix.of (fun row inner ↦ entries (Sum.inl (row, inner))))
        (Matrix.of (fun inner col ↦ entries (Sum.inr (inner, col)))) : WithTop ℝ)) := by
  -- The finite graph is given by one polynomial equation.
  simpa only [eval_lossPolynomial] using Function.isSemialgebraic_eval (lossPolynomial A)

/-- The finite graph of the coordinate loss is the zero set of the loss polynomial
minus the output variable. -/
theorem NMF.mem_lossGraph_iff (A : Matrix m n ℝ) (point : Option (Sum (m × r) (r × n)) → ℝ) :
    point ∈ Function.finiteGraph (fun entries : Sum (m × r) (r × n) → ℝ ↦
      (loss A (Matrix.of (fun row inner ↦ entries (Sum.inl (row, inner))))
        (Matrix.of (fun inner col ↦ entries (Sum.inr (inner, col)))) : WithTop ℝ)) ↔
      eval point (rename some (lossPolynomial A) - MvPolynomial.X none) = 0 := by
  -- Specialize the graph equation to the polynomial representing the coordinate loss.
  simpa only [eval_lossPolynomial] using
    Function.mem_finiteGraph_coe_eval_iff (lossPolynomial A) point
