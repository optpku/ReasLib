/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LBFGS
public import ReasLib.Optimization.BFGS.InverseUpdate
import Mathlib.Tactic.Ring

/-!
# The matrix action of a one-pair L-BFGS update

With identity initialization and one stored secant pair, the L-BFGS two-loop
recursion acts on a vector by the memoryless inverse BFGS matrix. The identity
also holds at zero curvature under Lean's convention for real inversion.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 5.7.
-/

public section

open InnerProductSpace

namespace LBFGS

variable {n : ℕ}

/-- With one stored correction pair and identity initialization, the L-BFGS two-loop
recursion agrees with the action of the memoryless inverse BFGS matrix on `g`.
The equality also holds at zero curvature. -/
theorem twoLoop_singleton_eq_memorylessInverseUpdate
    (g s y : EuclideanSpace ℝ (Fin n)) :
    let entry : CorrectionPair (EuclideanSpace ℝ (Fin n)) := { s := s, y := y }
    twoLoop (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g [entry] =
      Matrix.toEuclideanLin (BFGS.memorylessInverseUpdate s y) g := by
  change twoLoop (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g [⟨s, y⟩] = _
  rw [twoLoop_singleton, BFGS.memorylessInverseUpdate_eq_product]
  have inner_eq_dot (u v : EuclideanSpace ℝ (Fin n)) : inner ℝ u v = dotProduct u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [CorrectionPair.rho, rho_eq_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.one_mulVec, WithLp.toLp_ofLp, inner_eq_dot]
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, BFGS.rightFactor_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end LBFGS
