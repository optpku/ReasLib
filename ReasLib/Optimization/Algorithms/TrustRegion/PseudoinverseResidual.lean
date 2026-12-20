/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Pseudoinverse

/-!
# Residual bound for a pseudoinverse correction

The bound compares an effective radius with the norm of the correction
`(A⁺)ᵀ c`. If the radius reaches that norm, the residual tolerance must
be zero. For a smaller radius, the tolerance is bounded by the norm of
the residual obtained by subtracting the image under `Aᵀ` of the correction
scaled to that radius.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

public section

open scoped Matrix

noncomputable section

namespace ReasLib.Optimization.TrustRegion

variable {m n : ℕ}

/-- The two-branch bound for the transposed Moore–Penrose pseudoinverse correction
of `ck`. If the effective radius `ρ` is at least the norm of the correction,
`ξ` is zero. If `ρ` is smaller, `ξ` is bounded above by the residual norm
after scaling the correction by `ρ` divided by its norm. -/
@[expose] def PseudoinverseResidualBound
    (ck : EuclideanSpace ℝ (Fin m))
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (ρ ξ : ℝ) : Prop :=
  (ρ ≥ ‖(Ak⁺).transpose.toEuclideanLin ck‖ → ξ = 0) ∧
    (ρ < ‖(Ak⁺).transpose.toEuclideanLin ck‖ →
      ξ ≤ ‖ck - Ak.transpose.toEuclideanLin
          ((ρ / ‖(Ak⁺).transpose.toEuclideanLin ck‖) •
            (Ak⁺).transpose.toEuclideanLin ck)‖)

/-- The pseudoinverse residual bound is equivalent to the zero condition at or
above the correction norm and the scaled residual norm bound below it. -/
theorem pseudoinverseResidualBound_iff
    (ck : EuclideanSpace ℝ (Fin m))
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (ρ ξ : ℝ) :
    PseudoinverseResidualBound ck Ak ρ ξ ↔
      (ρ ≥ ‖(Ak⁺).transpose.toEuclideanLin ck‖ → ξ = 0) ∧
        (ρ < ‖(Ak⁺).transpose.toEuclideanLin ck‖ →
          ξ ≤ ‖ck - Ak.transpose.toEuclideanLin
              ((ρ / ‖(Ak⁺).transpose.toEuclideanLin ck‖) •
                (Ak⁺).transpose.toEuclideanLin ck)‖) :=
  Iff.rfl

end ReasLib.Optimization.TrustRegion
