/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Analysis.InverseProblems.SingularValueDecay

/-!
# Predictive risk and singular-value decay

Scaling a data vector by a singular value multiplies its predictive risk by the
square of that value. Under exact algebraic square decay for an infinite singular
system, the multiplier at positive index `i` is `c * (i : ℝ) ^ (-p)`. For a
reference vector normalized to unit predictive risk, the scaled risk is exactly
this power law.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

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
