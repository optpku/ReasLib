/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Secant

/-!
# Least-change quasi-Newton updates

A least-change inverse Hessian update minimizes a prescribed real-valued
measure of the matrix change among matrices satisfying `H₊ y = s`.
The corresponding Hessian update minimizes its change subject to
`B₊ s = y`. The lemmas expose the secant equations and comparison
inequalities in both operator and matrix-vector form.
-/

public section

namespace QuasiNewton

variable {n : ℕ}
variable {δ : Matrix (Fin n) (Fin n) ℝ → ℝ}

/-- A least-change update minimizes the change from the previous matrix
among all matrices sending the first vector to the second. For a Hessian
update use the step and the gradient difference in this order. An inverse
update uses the gradient difference and the step. -/
@[expose] def IsLeastChangeUpdate
    (δ : Matrix (Fin n) (Fin n) ℝ → ℝ) (Bk Bk1 : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) : Prop :=
  satisfiesQuasiNewtonEquation Bk1.toEuclideanLin s y ∧
    ∀ B : Matrix (Fin n) (Fin n) ℝ,
      satisfiesQuasiNewtonEquation B.toEuclideanLin s y →
        δ (Bk1 - Bk) ≤ δ (B - Bk)

/-- A least-change update satisfies the quasi-Newton equation. -/
theorem IsLeastChangeUpdate.secantEquation
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeUpdate δ Bk Bk1 s y) :
    satisfiesQuasiNewtonEquation Bk1.toEuclideanLin s y :=
  h.1

/-- A least-change update satisfies the matrix-vector equation
`Bk1.mulVec s.ofLp = y.ofLp`. -/
theorem IsLeastChangeUpdate.secantEquation_apply
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeUpdate δ Bk Bk1 s y) :
    Bk1.mulVec s.ofLp = y.ofLp :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp h.1

/-- A least-change update has objective value at most that of any matrix `B`
satisfying the same quasi-Newton equation. -/
theorem IsLeastChangeUpdate.le_changeMeasure
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeUpdate δ Bk Bk1 s y) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : satisfiesQuasiNewtonEquation B.toEuclideanLin s y) :
    δ (Bk1 - Bk) ≤ δ (B - Bk) :=
  h.2 B hB

/-- A least-change update has objective value at most that of any matrix `B`
with `B.mulVec s.ofLp = y.ofLp`. -/
theorem IsLeastChangeUpdate.le_changeMeasure_apply
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeUpdate δ Bk Bk1 s y) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.mulVec s.ofLp = y.ofLp) :
    δ (Bk1 - Bk) ≤ δ (B - Bk) :=
  h.2 B <| satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mpr hB

end QuasiNewton
