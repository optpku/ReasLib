module

public import ReasLib.Analysis.Matrix.Pseudoinverse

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
