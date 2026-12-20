/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Run
public import ReasLib.Optimization.BFGS.InverseUpdate.Compact

/-!
# Inverse BFGS run conditions

An inverse BFGS run uses zero stopping tolerance. At each nonterminal
stage the displacement and gradient difference have positive curvature
pairing, and the inverse Hessian approximation in coordinates advances by
the compact inverse BFGS update. The run conditions also let an existing
quasi-Newton run on the same sequences be viewed at zero tolerance.
-/

public section

namespace BFGS

variable {n : ℕ}

/-- The additional inverse-BFGS laws on the iterate sequence `x`, inverse-Hessian
approximations `H`, and recorded gradients `g`. The stopping tolerance `ε` is zero.
At every stage with `ε < ‖g k‖`, the displacement and gradient difference have
positive coordinate dot product, and the next inverse approximation satisfies the
compact BFGS matrix recurrence. -/
structure IsInverseRun (ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : ℕ → EuclideanSpace ℝ (Fin n)) : Prop where
  epsilon_eq_zero : ε = 0
  curvature_pos (k : ℕ) (_ : ε < ‖g k‖) :
    0 < dotProduct (x (k + 1) - x k).ofLp (g (k + 1) - g k).ofLp
  bfgs_update (k : ℕ) (_ : ε < ‖g k‖) :
    Matrix.toEuclideanLin.symm (H (k + 1)) =
      bfgsInverseUpdate (Matrix.toEuclideanLin.symm (H k)) (x (k + 1) - x k) (g (k + 1) - g k)

namespace IsInverseRun

variable {ε : ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- At a nonterminal inverse-BFGS stage, curvature is positive and the next
inverse approximation in coordinates is the compact BFGS update. -/
theorem stepSpec (h : IsInverseRun ε x H g) {k : ℕ} (hk : ε < ‖g k‖) :
    0 < dotProduct (x (k + 1) - x k).ofLp (g (k + 1) - g k).ofLp ∧
      Matrix.toEuclideanLin.symm (H (k + 1)) =
        bfgsInverseUpdate (Matrix.toEuclideanLin.symm (H k)) (x (k + 1) - x k) (g (k + 1) - g k) :=
  ⟨h.curvature_pos k hk, h.bfgs_update k hk⟩

/-- Quasi-Newton run evidence on sequences satisfying the additional inverse-BFGS
laws gives quasi-Newton run evidence with tolerance zero on the same sequences. -/
def run {f : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α : ℕ → ℝ} (h : IsInverseRun ε x H g) (hr : QuasiNewton.Run f ε x H g d α) :
    QuasiNewton.Run f 0 x H g d α := by
  rw [← h.epsilon_eq_zero]
  exact hr

end IsInverseRun

end BFGS
