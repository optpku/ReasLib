/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Stepsizes for projected subgradient methods

The half-squared-diameter rule uses `√(2 Θ) / (L √(k + 1))`. Its
adaptive version replaces `L` by the selected direction norm when that
norm is positive. The dynamic rule uses `1 / (‖v‖ √(k + 1))` for a
nonzero direction and `1 / L` at zero.

For nonnegative stepsizes tending to zero whose prefix sums diverge,
the ratio of the prefix sum of squares to the prefix sum of the
stepsizes tends to zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

noncomputable section

/-- The projected-subgradient half-squared-diameter stepsize `√(2 Θ) / (L √(k + 1))`. -/
def projectedSubgradientHalfSquaredDiameterStepsize (Θ L : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * Θ) / (L * Real.sqrt ((k : ℝ) + 1))

/-- The adaptive projected-subgradient stepsize using the vector norm, with the constant-rule
fallback when the vector is zero. -/
def projectedSubgradientAdaptiveHalfSquaredDiameterStepsize {E : Type*} [NormedAddCommGroup E]
    (Θ L : ℝ) (k : ℕ) (v : E) : ℝ :=
  if ‖v‖ = 0 then
    projectedSubgradientHalfSquaredDiameterStepsize Θ L k
  else
    Real.sqrt (2 * Θ) / (‖v‖ * Real.sqrt ((k : ℝ) + 1))

/-- A sequence uses the constant projected-subgradient half-squared-diameter stepsize rule when
each term equals the named scalar formula. -/
def projectedSubgradientUsesHalfSquaredDiameterStepsize
    (Θ L : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ k, t k = projectedSubgradientHalfSquaredDiameterStepsize Θ L k

/-- A sequence uses the adaptive projected-subgradient half-squared-diameter stepsize rule when
each term equals the adaptive formula evaluated at its corresponding vector. -/
def projectedSubgradientUsesAdaptiveHalfSquaredDiameterStepsize {E : Type*}
    [NormedAddCommGroup E] (Θ L : ℝ) (v : ℕ → E) (t : ℕ → ℝ) : Prop :=
  ∀ k, t k = projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k (v k)

/-- At a zero vector, the adaptive half-squared-diameter rule uses the constant-rule stepsize. -/
@[simp] theorem projectedSubgradientAdaptiveHalfSquaredDiameterStepsize_zero
    {E : Type*} [NormedAddCommGroup E] (Θ L : ℝ) (k : ℕ) :
    projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k (0 : E) =
      projectedSubgradientHalfSquaredDiameterStepsize Θ L k := by
  simp [projectedSubgradientAdaptiveHalfSquaredDiameterStepsize]

/-- At a nonzero vector, the adaptive half-squared-diameter rule uses its norm in the denominator. -/
theorem projectedSubgradientAdaptiveHalfSquaredDiameterStepsize_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] {Θ L : ℝ} {k : ℕ} {v : E} (hv : v ≠ 0) :
    projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k v =
      Real.sqrt (2 * Θ) / (‖v‖ * Real.sqrt ((k : ℝ) + 1)) := by
  have hnorm : ‖v‖ ≠ 0 := by
    simpa [norm_eq_zero] using hv
  simp [projectedSubgradientAdaptiveHalfSquaredDiameterStepsize, hnorm]

/-- Each term of a sequence using the constant rule equals its half-squared-diameter stepsize. -/
theorem projectedSubgradientUsesHalfSquaredDiameterStepsize_apply
    {Θ L : ℝ} {t : ℕ → ℝ}
    (h : projectedSubgradientUsesHalfSquaredDiameterStepsize Θ L t) (k : ℕ) :
    t k = projectedSubgradientHalfSquaredDiameterStepsize Θ L k :=
  h k

/-- Each term of an adaptive sequence is the half-squared-diameter stepsize at its selected vector. -/
theorem projectedSubgradientUsesAdaptiveHalfSquaredDiameterStepsize_apply
    {E : Type*} [NormedAddCommGroup E] {Θ L : ℝ} {v : ℕ → E} {t : ℕ → ℝ}
    (h : projectedSubgradientUsesAdaptiveHalfSquaredDiameterStepsize Θ L v t) (k : ℕ) :
    t k = projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k (v k) :=
  h k

section

variable {E : Type*} [NormedAddCommGroup E]

/-- The dynamic projected-subgradient stepsize is `1 / L` at a zero selected vector
and `1 / (‖v‖ √(k + 1))` at a nonzero selected vector. -/
def projectedSubgradientDynamicStepsize (L : ℝ) (k : ℕ) (v : E) : ℝ :=
  if ‖v‖ = 0 then
    1 / L
  else
    1 / (‖v‖ * Real.sqrt ((k : ℝ) + 1))

/-- At a zero selected vector, the dynamic stepsize is the fallback `1 / L`. -/
@[simp] theorem projectedSubgradientDynamicStepsize_zero
    (L : ℝ) (k : ℕ) :
    projectedSubgradientDynamicStepsize L k (0 : E) = 1 / L := by
  simp [projectedSubgradientDynamicStepsize]

/-- At a nonzero selected vector, the dynamic stepsize is `1 / (‖v‖ √(k + 1))`. -/
theorem projectedSubgradientDynamicStepsize_of_ne_zero
    {L : ℝ} {k : ℕ} {v : E} (hv : v ≠ 0) :
    projectedSubgradientDynamicStepsize L k v =
      1 / (‖v‖ * Real.sqrt ((k : ℝ) + 1)) := by
  have hnorm : ‖v‖ ≠ 0 := by
    simpa [norm_eq_zero] using hv
  simp [projectedSubgradientDynamicStepsize, hnorm]

end

namespace ReasLib.Optimization.Subgradient

open Filter Topology

/-- For nonnegative stepsizes tending to zero with divergent prefix sums, the ratio of the
prefix sum of squares to the prefix sum of the stepsizes tends to zero. Both sums include
indices zero through `k`. -/
theorem prefix_sq_sum_div_sum_tendsto_zero
    (α : ℕ → ℝ)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_tendsto_zero : Tendsto α atTop (nhds 0))
    (hα_sum_diverges : Tendsto (fun k : ℕ ↦ (Finset.range (k + 1)).sum α) atTop atTop) :
    Tendsto
      (fun k : ℕ ↦
        ((Finset.range (k + 1)).sum (fun t ↦ α t ^ 2)) / ((Finset.range (k + 1)).sum α))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun k : ℕ ↦ (Finset.range k).sum α) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mp hα_sum_diverges
  have hsmall : (fun t ↦ α t ^ 2) =o[atTop] α := by
    simpa only [pow_two, one_mul] using
      ((Asymptotics.isLittleO_one_iff ℝ).mpr hα_tendsto_zero).mul_isBigO
        (Asymptotics.isBigO_refl α atTop)
  exact ((hsmall.sum_range hα_nonneg hsum).tendsto_div_nhds_zero).comp (tendsto_add_atTop_nat 1)

end ReasLib.Optimization.Subgradient
