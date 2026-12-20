/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Lower norm bounds for linear operators

An invertible continuous linear map controls the norm of its input by
the norm of its output times the operator norm of its inverse. A continuous
linear equivalence also gives a lower bound with the reciprocal inverse
norm. A real linear operator with lower bound `γ₀ > 0` retains a lower
bound of `γ₀ / 2` under a perturbation of operator norm at most `γ₀ / 2`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapters 1, 3, 5, and 12.
-/

public section

namespace ContinuousLinearMap

/-- An invertible continuous linear map controls the norm of a vector by the norm of
its image times the operator norm of the inverse. -/
theorem norm_le_norm_inverse_mul_norm_apply
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (hA : A.IsInvertible) (z : E) :
    ‖z‖ ≤ ‖A.inverse‖ * ‖A z‖ := by
  calc
    ‖z‖ = ‖A.inverse (A z)‖ := by rw [hA.inverse_apply_self]
    _ ≤ ‖A.inverse‖ * ‖A z‖ := A.inverse.le_opNorm (A z)

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [NormedSpace ℝ Point]
variable [NormedAddCommGroup Multiplier] [NormedSpace ℝ Multiplier]

/-- If `T` has positive lower norm bound `γ0` and `‖S - T‖ ≤ γ0 / 2`, then `S` has
lower norm bound `γ0 / 2`. -/
lemma half_mul_norm_le_of_norm_sub_le
    (S T : Multiplier →L[ℝ] Point)
    {γ0 : ℝ}
    (hγ0_pos : 0 < γ0)
    (hT : ∀ y : Multiplier, γ0 * ‖y‖ ≤ ‖T y‖)
    (hclose : ‖S - T‖ ≤ γ0 / 2) :
    ∀ y : Multiplier, (γ0 / 2) * ‖y‖ ≤ ‖S y‖ := by
  intro y
  -- The perturbation term is controlled by the operator norm of `S - T`.
  have hpert :
      ‖(S - T) y‖ ≤ (γ0 / 2) * ‖y‖ := by
    calc
      ‖(S - T) y‖ ≤ ‖S - T‖ * ‖y‖ := (S - T).le_opNorm y
      _ ≤ (γ0 / 2) * ‖y‖ := by
        gcongr
  -- Rewrite `T y` through `S y` and the perturbation, then absorb the error.
  have htri :
      ‖T y‖ ≤ ‖S y‖ + ‖(S - T) y‖ := by
    calc
      ‖T y‖ = ‖S y - (S - T) y‖ := by
        simp
      _ ≤ ‖S y‖ + ‖(S - T) y‖ := norm_sub_le _ _
  nlinarith only [hT y, hpert, htri, hγ0_pos]

end ContinuousLinearMap

namespace ContinuousLinearEquiv

/-- The reciprocal of the inverse operator norm gives a lower norm bound for a
continuous linear equivalence between real normed spaces. -/
lemma inv_norm_symm_mul_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] F)
    (z : E) :
    (1 / ‖(A.symm : F →L[ℝ] E)‖) * ‖z‖ ≤ ‖A z‖ := by
  -- Rewrite `z` through `A.symm (A z)` and then divide the operator-norm estimate by
  -- `‖A.symm‖`.
  rcases A.subsingleton_or_norm_symm_pos with hsub | hsymm_pos
  · have hz : z = 0 := hsub.elim z 0
    simp [hz]
  · have hbound : ‖z‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A z‖ := by
      calc
        ‖z‖ = ‖(A.symm : F →L[ℝ] E) (A z)‖ := by
          simpa using congrArg norm (A.symm_apply_apply z)
        _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A z‖ := (A.symm : F →L[ℝ] E).le_opNorm (A z)
    have hdiv : ‖z‖ / ‖(A.symm : F →L[ℝ] E)‖ ≤ ‖A z‖ := by
      exact (div_le_iff₀ hsymm_pos).2 (by simpa [mul_comm] using hbound)
    simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

end ContinuousLinearEquiv
