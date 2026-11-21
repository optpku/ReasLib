module

public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Analysis.InverseProblems.SingularValueDecay

public section

namespace ContinuousLinearMap.SingularSystem

universe u v w

variable {H₁ : Type u} {H₂ : Type v} {n : Type w}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable [Fintype n]
variable {K : H₁ →L[ℝ] H₂}

/-- Under exact algebraic singular-value square decay for an infinite singular system,
scaling a reference vector `v` by the singular value at positive index `i` gives
predictive risk `(c * (i : ℝ) ^ (-p)) * predictiveRisk v`. -/
theorem HasAlgebraicSingularValueSquareDecay.predictiveRisk_smul_eq_mul
    {S : SingularSystem K} {h_length : S.length = ⊤} {c p : ℝ}
    (h_decay : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (v : EuclideanSpace ℝ n) (i : ℕ+) :
    predictiveRisk (S.singularValueSequence h_length i • v) =
      (c * (i : ℝ) ^ (-p)) * predictiveRisk v := by
  rw [predictiveRisk_smul, h_decay i]

/-- Under exact algebraic singular-value square decay for an infinite singular system,
scaling a quadrature-normalized vector `v` with `predictiveRisk v = 1` by the singular
value at positive index `i` gives predictive risk `c * (i : ℝ) ^ (-p)`. -/
theorem HasAlgebraicSingularValueSquareDecay.predictiveRisk_smul_eq
    {S : SingularSystem K} {h_length : S.length = ⊤} {c p : ℝ}
    (h_decay : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (v : EuclideanSpace ℝ n) (hv : predictiveRisk v = 1) (i : ℕ+) :
    predictiveRisk (S.singularValueSequence h_length i • v) =
      c * (i : ℝ) ^ (-p) := by
  rw [h_decay.predictiveRisk_smul_eq_mul v i, hv, mul_one]

end ContinuousLinearMap.SingularSystem
