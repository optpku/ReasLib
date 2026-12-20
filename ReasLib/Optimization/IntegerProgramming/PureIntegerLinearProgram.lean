/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.MixedInteger

/-!
# Pure integer linear programs

A pure integer linear program packages a linear objective `c · x` to maximize
and a system of real linear inequalities `Ax ≤ b`. Feasible points are the
nonnegative integer vectors satisfying the system. The membership lemmas express
integrality both as membership in the integer lattice and coordinatewise.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.1.
-/

open scoped IntegerVectorNotation Matrix

@[expose] public section

variable {m n : ℕ}

/-- A pure integer linear program packages the objective vector `c`,
constraint matrix `A`, and right-hand side `b` for maximizing
`c ⬝ᵥ x` subject to `A *ᵥ x ≤ b` and `x ∈ ℤ_+^n`. -/
structure PureIntegerLinearProgram (m n : ℕ) where
  objective : Fin n → ℝ
  constraintMatrix : Matrix (Fin m) (Fin n) ℝ
  constraintRhs : Fin m → ℝ

namespace PureIntegerLinearProgram

/-- Construct a pure integer linear program from its coefficient data. -/
def ofCoefficients
    (objective : Fin n → ℝ)
    (constraintMatrix : Matrix (Fin m) (Fin n) ℝ)
    (constraintRhs : Fin m → ℝ) :
    PureIntegerLinearProgram m n :=
  { objective := objective
    constraintMatrix := constraintMatrix
    constraintRhs := constraintRhs }

end PureIntegerLinearProgram

/-- The pure integer linear set
`{x | A *ᵥ x ≤ b ∧ 0 ≤ x ∧ x ∈ ℤ^n}`. -/
def pureIntegerLinearSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  primal_feasible_region A b ∩ Set.Ici (0 : Fin n → ℝ) ∩ ℤ^n

/-- Membership in `pureIntegerLinearSet A b` means satisfying `A *ᵥ x ≤ b`, nonnegativity, and
membership in the integer lattice `ℤ^n`. -/
theorem mem_pureIntegerLinearSet_iff_mem_integerVectors
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ pureIntegerLinearSet A b ↔
      A *ᵥ x ≤ b ∧ 0 ≤ x ∧ x ∈ ℤ^n := by
  rw [pureIntegerLinearSet, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_primal_feasible_region_iff]
  constructor
  · rintro ⟨⟨hAx, hx_nonneg⟩, hx_int⟩
    exact ⟨hAx, hx_nonneg, hx_int⟩
  · rintro ⟨hAx, hx_nonneg, hx_int⟩
    exact ⟨⟨hAx, hx_nonneg⟩, hx_int⟩

/-- Membership in `pureIntegerLinearSet A b` is equivalent to `A *ᵥ x ≤ b`,
`0 ≤ x`, and coordinatewise integrality. -/
theorem mem_pureIntegerLinearSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ pureIntegerLinearSet A b ↔
      A *ᵥ x ≤ b ∧ 0 ≤ x ∧ ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℝ) := by
  rw [mem_pureIntegerLinearSet_iff_mem_integerVectors, mem_integerVectors_iff_forall]
  simp [Set.mem_range, eq_comm]

namespace PureIntegerLinearProgram

/-- The real vectors satisfying the matrix inequalities, nonnegativity, and integrality of `P`. -/
def feasibleSet
    (P : PureIntegerLinearProgram m n) : Set (Fin n → ℝ) :=
  pureIntegerLinearSet P.constraintMatrix P.constraintRhs

/-- `P.feasibleSet` is the pure integer linear set defined by the constraint matrix and
right-hand side of `P`. -/
theorem feasibleSet_eq_pureIntegerLinearSet
    (P : PureIntegerLinearProgram m n) :
    P.feasibleSet = pureIntegerLinearSet P.constraintMatrix P.constraintRhs :=
  rfl

/-- Membership in `P.feasibleSet` means satisfying the matrix inequalities, nonnegativity, and the
integer lattice condition `x ∈ ℤ^n`. -/
theorem mem_feasibleSet_iff_mem_integerVectors
    (P : PureIntegerLinearProgram m n)
    (x : Fin n → ℝ) :
    x ∈ P.feasibleSet ↔
      P.constraintMatrix *ᵥ x ≤ P.constraintRhs ∧ 0 ≤ x ∧ x ∈ ℤ^n := by
  simpa [feasibleSet] using
    mem_pureIntegerLinearSet_iff_mem_integerVectors P.constraintMatrix P.constraintRhs x

/-- Membership in `P.feasibleSet` is equivalent to the matrix inequalities, nonnegativity, and
coordinatewise integrality. -/
theorem mem_feasibleSet_iff
    (P : PureIntegerLinearProgram m n)
    (x : Fin n → ℝ) :
    x ∈ P.feasibleSet ↔
      P.constraintMatrix *ᵥ x ≤ P.constraintRhs ∧
        0 ≤ x ∧ ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℝ) := by
  simpa [feasibleSet] using
    mem_pureIntegerLinearSet_iff P.constraintMatrix P.constraintRhs x

end PureIntegerLinearProgram
