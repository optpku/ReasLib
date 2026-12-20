/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image

/-!
# Binary polynomial programs

A binary polynomial program has a real multivariate polynomial objective and
finitely many polynomial equality constraints. Its feasible set consists of
vectors with coordinates in `{0, 1}` on which every constraint polynomial vanishes.
The module defines objective evaluation and characterizes the attained objective
values by the existence of a feasible binary vector with that value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.12.
-/

public section

/-- A `0`--`1` polynomial program with objective polynomial `f` and equality-constraint
polynomials `g_i` in `n` binary variables. -/
structure ZeroOnePolynomialProgram (m n : ℕ) where
  objective : MvPolynomial (Fin n) ℝ
  constraints : Fin m → MvPolynomial (Fin n) ℝ

namespace ZeroOnePolynomialProgram

/-- Construct a `0`--`1` polynomial program from its objective polynomial and constraint
polynomials. -/
def ofPolynomials
    {m n : ℕ}
    (objective : MvPolynomial (Fin n) ℝ)
    (constraints : Fin m → MvPolynomial (Fin n) ℝ) :
    ZeroOnePolynomialProgram m n :=
  { objective := objective
    constraints := constraints }

/-- The feasible points of `P` are the real vectors that satisfy every equality constraint and
have only binary coordinates. -/
def feasibleSet
    {m n : ℕ}
    (P : ZeroOnePolynomialProgram m n) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin m, MvPolynomial.eval x (P.constraints i) = 0) ∧
      (∀ j : Fin n, x j = 0 ∨ x j = 1)}

/-- Membership in `P.feasibleSet` is exactly the conjunction of polynomial equality constraints
and binary coordinate conditions. -/
theorem mem_feasibleSet_iff
    {m n : ℕ}
    {P : ZeroOnePolynomialProgram m n}
    {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔
      (∀ i : Fin m, MvPolynomial.eval x (P.constraints i) = 0) ∧
        (∀ j : Fin n, x j = 0 ∨ x j = 1) := by
  rfl

/-- The objective value of `x` for `P` is the evaluation of the objective polynomial at `x`. -/
noncomputable def objectiveValue
    {m n : ℕ}
    (P : ZeroOnePolynomialProgram m n)
    (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval x P.objective

/-- Unfolding equation for `P.objectiveValue x`. -/
theorem objectiveValue_def
    {m n : ℕ}
    (P : ZeroOnePolynomialProgram m n)
    (x : Fin n → ℝ) :
    P.objectiveValue x = MvPolynomial.eval x P.objective := by
  rfl

/-- The set of objective values attained by feasible binary points of `P`. -/
noncomputable def objectiveValues
    {m n : ℕ}
    (P : ZeroOnePolynomialProgram m n) : Set ℝ :=
  P.objectiveValue '' P.feasibleSet

/-- Membership in `P.objectiveValues` means that some feasible binary vector attains the value
`r`. -/
theorem mem_objectiveValues_iff
    {m n : ℕ}
    {P : ZeroOnePolynomialProgram m n}
    {r : ℝ} :
    r ∈ P.objectiveValues ↔
      ∃ x : Fin n → ℝ, x ∈ P.feasibleSet ∧ P.objectiveValue x = r := by
  simp [objectiveValues, Set.mem_image]

/-- Membership in `P.objectiveValues` is equivalent to the existence of a feasible binary vector
attaining the value `r`. -/
theorem mem_objectiveValues_iff_exists_feasible
    {m n : ℕ}
    {P : ZeroOnePolynomialProgram m n}
    {r : ℝ} :
    r ∈ P.objectiveValues ↔
      ∃ x : Fin n → ℝ, x ∈ P.feasibleSet ∧ P.objectiveValue x = r := by
  exact mem_objectiveValues_iff

end ZeroOnePolynomialProgram

end
