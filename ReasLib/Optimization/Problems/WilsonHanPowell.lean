/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Wilson–Han–Powell quadratic subproblems

The sequential quadratic programming model minimizes
`gᵀ d + (1 / 2) dᵀ B d` over directions `d`. Its linearized equality
residuals must vanish, and its linearized inequality residuals must be
nonnegative. A solution is a feasible direction attaining the minimum
of this quadratic model.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 12.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization

variable {n me mi : ℕ}

/-- The Wilson–Han–Powell mixed equality and inequality SQP subproblem on `ℝ^n`
with `me` equality rows and `mi` inequality rows. -/
structure WilsonHanPowellSubproblem (n me mi : ℕ) where
  B : Matrix (Fin n) (Fin n) ℝ
  g : Fin n → ℝ
  Aeq : Matrix (Fin me) (Fin n) ℝ
  ceq : Fin me → ℝ
  Aineq : Matrix (Fin mi) (Fin n) ℝ
  cineq : Fin mi → ℝ

namespace WilsonHanPowellSubproblem

/-- The quadratic objective `d ↦ gᵀ d + (1 / 2) dᵀ B d`. -/
def objective
    (P : WilsonHanPowellSubproblem n me mi) (d : Fin n → ℝ) : ℝ :=
  dotProduct P.g d + (1 / 2 : ℝ) * dotProduct d (P.B.mulVec d)

/-- The feasible directions have zero equality residuals and nonnegative inequality residuals. -/
def feasibleSet (P : WilsonHanPowellSubproblem n me mi) : Set (Fin n → ℝ) :=
  {d | P.Aeq.mulVec d + P.ceq = 0 ∧ ∀ i : Fin mi, 0 ≤ (P.Aineq.mulVec d) i + P.cineq i}

/-- Unfolding `d ∈ P.feasibleSet` gives the equality
and inequality feasibility conditions. -/
@[simp] theorem mem_feasibleSet_iff
    (P : WilsonHanPowellSubproblem n me mi) (d : Fin n → ℝ) :
    d ∈ P.feasibleSet ↔
      P.Aeq.mulVec d + P.ceq = 0 ∧
        ∀ i : Fin mi, 0 ≤ (P.Aineq.mulVec d) i + P.cineq i :=
  Iff.rfl

/-- A solution is a feasible direction that
minimizes the quadratic objective over the feasible set. -/
def IsSolution
    (P : WilsonHanPowellSubproblem n me mi) (d : Fin n → ℝ) : Prop :=
  d ∈ P.feasibleSet ∧ IsMinOn P.objective P.feasibleSet d

/-- Unfolding `P.IsSolution d` gives
feasibility together with global minimality on `P.feasibleSet`. -/
theorem isSolution_iff
    (P : WilsonHanPowellSubproblem n me mi) (d : Fin n → ℝ) :
    P.IsSolution d ↔ d ∈ P.feasibleSet ∧ IsMinOn P.objective P.feasibleSet d :=
  Iff.rfl

end WilsonHanPowellSubproblem

end ReasLib.Optimization
