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

/-- An inverse-Hessian update `Hk1` from `Hk` is least-change for the objective `δ`
if it satisfies the inverse-form quasi-Newton equation for `y s` and minimizes
`δ (H - Hk)` among all matrices `H` satisfying the same equation. -/
@[expose] def IsLeastChangeInverseUpdate
    (δ : Matrix (Fin n) (Fin n) ℝ → ℝ) (Hk Hk1 : Matrix (Fin n) (Fin n) ℝ) (y s : EuclideanSpace ℝ (Fin n)) : Prop :=
  satisfiesQuasiNewtonEquation Hk1.toEuclideanLin y s ∧
    ∀ H : Matrix (Fin n) (Fin n) ℝ,
      satisfiesQuasiNewtonEquation H.toEuclideanLin y s → δ (Hk1 - Hk) ≤ δ (H - Hk)

/-- A least-change inverse-Hessian update satisfies the inverse-form quasi-Newton equation. -/
theorem IsLeastChangeInverseUpdate.secantEquation
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeInverseUpdate δ Hk Hk1 y s) :
    satisfiesQuasiNewtonEquation Hk1.toEuclideanLin y s :=
  h.1

/-- A least-change inverse-Hessian update satisfies the matrix-vector equation
`Hk1.mulVec y.ofLp = s.ofLp`. -/
theorem IsLeastChangeInverseUpdate.secantEquation_apply
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeInverseUpdate δ Hk Hk1 y s) :
    Hk1.mulVec y.ofLp = s.ofLp :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp h.1

/-- A least-change inverse-Hessian update has objective value at most that of any matrix `H`
satisfying the same inverse-form quasi-Newton equation. -/
theorem IsLeastChangeInverseUpdate.le_changeMeasure
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeInverseUpdate δ Hk Hk1 y s) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : satisfiesQuasiNewtonEquation H.toEuclideanLin y s) :
    δ (Hk1 - Hk) ≤ δ (H - Hk) :=
  h.2 H hH

/-- A least-change inverse-Hessian update has objective value at most that of any matrix `H`
with `H.mulVec y.ofLp = s.ofLp`. -/
theorem IsLeastChangeInverseUpdate.le_changeMeasure_apply
    {Hk Hk1 : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeInverseUpdate δ Hk Hk1 y s) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.mulVec y.ofLp = s.ofLp) :
    δ (Hk1 - Hk) ≤ δ (H - Hk) :=
  h.2 H <| satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mpr hH

/-- A Hessian update `Bk1` from `Bk` is least-change for the objective `δ` if it
satisfies the Hessian-form quasi-Newton equation for `s y` and minimizes
`δ (B - Bk)` among all matrices `B` satisfying the same equation. -/
@[expose] def IsLeastChangeHessianUpdate
    (δ : Matrix (Fin n) (Fin n) ℝ → ℝ) (Bk Bk1 : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) : Prop :=
  satisfiesQuasiNewtonEquationHessianForm Bk1.toEuclideanLin s y ∧
    ∀ B : Matrix (Fin n) (Fin n) ℝ,
      satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y →
        δ (Bk1 - Bk) ≤ δ (B - Bk)

/-- A least-change Hessian update satisfies the Hessian-form quasi-Newton equation. -/
theorem IsLeastChangeHessianUpdate.secantEquation
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeHessianUpdate δ Bk Bk1 s y) :
    satisfiesQuasiNewtonEquationHessianForm Bk1.toEuclideanLin s y :=
  h.1

/-- A least-change Hessian update satisfies the matrix-vector equation
`Bk1.mulVec s.ofLp = y.ofLp`. -/
theorem IsLeastChangeHessianUpdate.secantEquation_apply
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeHessianUpdate δ Bk Bk1 s y) :
    Bk1.mulVec s.ofLp = y.ofLp :=
  satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp h.1

/-- A least-change Hessian update has objective value at most that of any matrix `B`
satisfying the same Hessian-form quasi-Newton equation. -/
theorem IsLeastChangeHessianUpdate.le_changeMeasure
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeHessianUpdate δ Bk Bk1 s y) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y) :
    δ (Bk1 - Bk) ≤ δ (B - Bk) :=
  h.2 B hB

/-- A least-change Hessian update has objective value at most that of any matrix `B`
with `B.mulVec s.ofLp = y.ofLp`. -/
theorem IsLeastChangeHessianUpdate.le_changeMeasure_apply
    {Bk Bk1 : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (h : IsLeastChangeHessianUpdate δ Bk Bk1 s y) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.mulVec s.ofLp = y.ofLp) :
    δ (Bk1 - Bk) ≤ δ (B - Bk) :=
  h.2 B <| satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mpr hB

end QuasiNewton
