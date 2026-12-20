/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Function
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Semialgebraic graphs on zero-pattern pieces

A function with values in `WithTop ℝ` is semialgebraic when its finite graph
is given by polynomial values on finitely many pieces of the following form.
Each piece imposes zero equations on a designated set of coordinates and
strict polynomial inequalities on the remaining coordinates. The graph
presentation adds an equation equating the output to the piece's polynomial.
-/

public section

open MvPolynomial

/-- A finite graph given by polynomial values on zero-pattern pieces
with strict tests outside the designated zero coordinates is semialgebraic. -/
theorem Function.isSemialgebraic_of_zeroPatterns {ι P : Type*} [Finite ι] [Finite P] [DecidableEq ι]
    {f : (ι → ℝ) → WithTop ℝ} (zeros : P → Finset ι)
    (strict : ι → MvPolynomial ι ℝ) (value : P → MvPolynomial ι ℝ)
    (h : ∀ x (r : ℝ), f x = (r : WithTop ℝ) ↔ ∃ p,
      (∀ i, if i ∈ zeros p then x i = 0 else 0 < MvPolynomial.eval x (strict i)) ∧ r = MvPolynomial.eval x (value p)) :
    Function.isSemialgebraic f := by
  classical
  -- The output coordinate gives one additional equality on each input piece.
  let eqPoly (p : P) : Option ι → MvPolynomial (Option ι) ℝ
    | none => X none - rename some (value p)
    | some i => if i ∈ zeros p then X (some i) else 0
  let ltPoly (p : P) : Option ι → MvPolynomial (Option ι) ℝ
    | none => -1
    | some i => if i ∈ zeros p then -1 else -rename some (strict i)
  refine Function.isSemialgebraic_iff.mpr (Set.isSemialgebraic_of_finitePresentation eqPoly ltPoly ?_)
  intro x
  refine Function.mem_finiteGraph.trans ((h (x ∘ some) (x none)).trans ?_)
  have hin (p : P) (i : ι) :
      (MvPolynomial.eval x (eqPoly p (some i)) = 0 ∧ MvPolynomial.eval x (ltPoly p (some i)) < 0) ↔
        (if i ∈ zeros p then x (some i) = 0 else 0 < MvPolynomial.eval (x ∘ some) (strict i)) := by
    by_cases hi : i ∈ zeros p
    · simp only [eqPoly, ltPoly, ite_eq_left hi, eval_X, map_neg, map_one, neg_lt_zero,
        zero_lt_one, and_true]
    · simp only [eqPoly, ltPoly, ite_eq_right hi, map_zero, map_neg, eval_rename, neg_lt_zero,
        true_and]
  simp only [Option.forall, eqPoly, ltPoly, map_sub, eval_X, eval_rename, sub_eq_zero,
    map_neg, map_one, neg_lt_zero, zero_lt_one, and_true, hin, Function.comp_apply]
  exact exists_congr fun _ ↦ and_comm
