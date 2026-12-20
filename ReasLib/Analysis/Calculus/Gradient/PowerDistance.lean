/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Gradients of powers of the distance

The centered power-distance is the `p`-th power of the distance from a fixed
center `x₀`, scaled by `1 / p`. On a real Hilbert space, for `p > 1` it has
gradient `‖x - x₀‖ ^ (p - 2) • (x - x₀)` at every point, including the center.
The module also provides differentiability lemmas for `p ≥ 2`.
-/

open scoped Gradient

noncomputable section

@[expose] public section

universe u

section Basic

variable {E : Type u} [NormedAddCommGroup E]

/-- The power-distance from a center `x₀`, namely `x ↦ (1 / p) * ‖x - x₀‖^p`. -/
def powerDistance (p : ℝ) (x0 : E) : E → ℝ :=
  fun x ↦ (1 / p) * ‖x - x0‖ ^ p

/-- Expanding `powerDistance p x₀` at `x` yields `(1 / p) * ‖x - x₀‖^p`. -/
theorem powerDistance_apply (p : ℝ) (x0 x : E) :
    powerDistance p x0 x = (1 / p) * ‖x - x0‖ ^ p :=
  rfl

end Basic

section Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For `p > 1`, the centered power-distance has gradient
`‖x - x₀‖^(p - 2) • (x - x₀)` at `x`. -/
theorem hasGradientAt_powerDistance_of_one_lt
    {p : ℝ} (hp : 1 < p) (x0 x : E) :
    HasGradientAt (powerDistance p x0)
      (‖x - x0‖ ^ (p - 2) • (x - x0)) x := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp.le).ne'
  have htoDual_innerSL (z : E) : (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ) z) = z := by
    apply ext_inner_right ℝ
    intro y
    simp [InnerProductSpace.toDual_symm_apply]
  have hsub : HasFDerivAt (fun y : E ↦ y - x0) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x0
  have hnorm :
      HasFDerivAt (fun y : E ↦ ‖y - x0‖ ^ p)
        ((p * ‖x - x0‖ ^ (p - 2)) • innerSL ℝ (x - x0)) x := by
    convert (hasFDerivAt_norm_rpow (x - x0) hp).comp x hsub using 1 <;> try rfl
  have hscaled :
      HasFDerivAt (fun y : E ↦ (1 / p) * ‖y - x0‖ ^ p)
        (((1 / p) * (p * ‖x - x0‖ ^ (p - 2))) • innerSL ℝ (x - x0)) x := by
    convert hnorm.const_smul (1 / p) using 1 <;> try rfl
    · simp [smul_smul, mul_assoc, mul_comm, mul_left_comm]
  have hgrad :
      HasGradientAt (fun y : E ↦ (1 / p) * ‖y - x0‖ ^ p)
        (‖x - x0‖ ^ (p - 2) • (x - x0)) x := by
    simpa [one_div, smul_smul, mul_assoc, mul_comm, mul_left_comm, hp0, sub_eq_add_neg,
      htoDual_innerSL] using hscaled.hasGradientAt
  change HasGradientAt (fun y : E ↦ (1 / p) * ‖y - x0‖ ^ p)
    (‖x - x0‖ ^ (p - 2) • (x - x0)) x
  exact hgrad

/-- For `p ≥ 2`, the centered power-distance has gradient
`‖x - x₀‖^(p - 2) • (x - x₀)` at `x`. -/
theorem hasGradientAt_powerDistance
    {p : ℝ} (hp : 2 ≤ p) (x0 x : E) :
    HasGradientAt (powerDistance p x0)
      (‖x - x0‖ ^ (p - 2) • (x - x0)) x :=
  hasGradientAt_powerDistance_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hp) x0 x

/-- The power-distance is differentiable at every point when `p ≥ 2`. -/
theorem differentiableAt_powerDistance
    {p : ℝ} (hp : 2 ≤ p) (x0 x : E) :
    DifferentiableAt ℝ (powerDistance p x0) x :=
  (hasGradientAt_powerDistance hp x0 x).differentiableAt

/-- The power-distance is differentiable on the whole space when `p ≥ 2`. -/
theorem differentiable_powerDistance
    {p : ℝ} (hp : 2 ≤ p) (x0 : E) :
    Differentiable ℝ (powerDistance p x0) :=
  fun x ↦ differentiableAt_powerDistance hp x0 x

end Gradient
