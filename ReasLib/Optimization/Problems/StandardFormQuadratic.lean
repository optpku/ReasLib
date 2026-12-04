module

/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.Problems.QuadraticProgram

/-!
# Convex quadratic programs in standard form

A standard-form program minimizes a quadratic objective with a positive
semidefinite Hessian subject to linear equalities and coordinatewise
nonnegativity. The module embeds it into the general quadratic-program
model using the identity as the inequality matrix and zero as its bound.
The embedding preserves the objective and gives the stated feasible set.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace QuadraticProgramming

/-- A convex quadratic program in equality-constrained standard form minimizes
`(1 / 2) xᵀ Q x + cᵀ x` subject to `A x = b` and `x ≥ 0`. Convexity is recorded by the
positive semidefiniteness of `Q`. -/
structure StandardForm (n m : ℕ) where
  Q : Matrix (Fin n) (Fin n) ℝ
  hQ_convex : Q.PosSemidef
  c : EuclideanSpace ℝ (Fin n)
  A : Matrix (Fin m) (Fin n) ℝ
  b : EuclideanSpace ℝ (Fin m)

namespace StandardForm

variable {n m : ℕ}

/-- The positive semidefinite real Hessian of a standard-form quadratic program is symmetric. -/
theorem hQ_symm (P : StandardForm n m) : P.Q.IsSymm := by
  simpa [Matrix.isHermitian_iff_isSymm] using P.hQ_convex.isHermitian

/-- View a standard-form convex quadratic program as a quadratic program whose inequality
matrix is the identity and whose inequality bound is zero. -/
def toQuadraticProgram (P : StandardForm n m) : QuadraticProgram n m n where
  G := P.Q
  hG_symm := P.hQ_symm
  g := P.c
  Aeq := P.A
  beq := P.b
  Aineq := 1
  bineq := 0

/-- The standard-form objective is the objective of the associated quadratic program. -/
abbrev objective (P : StandardForm n m) : EuclideanSpace ℝ (Fin n) → ℝ :=
  P.toQuadraticProgram.objective

/-- Evaluating the associated quadratic program's objective at `x` gives `P.objective x`. -/
theorem objective_apply (P : StandardForm n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.toQuadraticProgram.objective x = P.objective x :=
  rfl

/-- The objective of `P` at `x` is `(1 / 2) xᵀ Q x + cᵀ x`. -/
theorem objective_eq (P : StandardForm n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.objective x =
      (1 / 2 : ℝ) * dotProduct x (P.Q.mulVec x) + dotProduct P.c x :=
  rfl

/-- The feasible set of a standard-form quadratic program is the feasible set of its
associated quadratic program with the identity inequality block. -/
abbrev feasibleSet (P : StandardForm n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  P.toQuadraticProgram.feasibleSet

/-- Membership in `P.feasibleSet` means solving `A x = b` with coordinatewise
nonnegativity `x ≥ 0`. -/
@[simp] theorem mem_feasibleSet_iff (P : StandardForm n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasibleSet ↔ P.A.mulVec x = P.b ∧ ∀ i : Fin n, 0 ≤ x i := by
  constructor
  · intro hx
    rcases (QuadraticProgram.mem_feasibleSet_iff P.toQuadraticProgram x).1 hx with ⟨hEq, hIneq⟩
    refine ⟨hEq, ?_⟩
    intro i
    simpa [toQuadraticProgram, Matrix.one_mulVec] using hIneq i
  · rintro ⟨hEq, hIneq⟩
    refine (QuadraticProgram.mem_feasibleSet_iff P.toQuadraticProgram x).2 ⟨hEq, ?_⟩
    intro i
    simpa [toQuadraticProgram, Matrix.one_mulVec] using hIneq i

end StandardForm

end QuadraticProgramming
