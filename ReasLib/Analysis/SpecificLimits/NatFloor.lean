/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A natural-floor stopping index

For a fixed positive scale `K`, the stopping index `⌊K ^ 2 / δ⌋₊` tends to
infinity as the positive noise level `δ` tends to zero. The corresponding
noise multiplier `δ * sqrt (⌊K ^ 2 / δ⌋₊) / K` is nonnegative and bounded above
by `sqrt δ`, so it tends to zero.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

public section

open Filter
open scoped Topology

namespace Real

/-- For positive scale `Knorm` and noise level `δ`, the stopping index
`⌊Knorm ^ 2 / δ⌋₊` bounds the noise multiplier
`δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm)` by `Real.sqrt δ`. -/
lemma mul_sqrt_natFloor_sq_div_le_sqrt
    {Knorm δ : ℝ}
    (hKnorm : 0 < Knorm) (hδ : 0 < δ) :
    δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm) ≤ Real.sqrt δ := by
  -- Compare the floor term to `‖K‖^2 / δ`, then simplify the resulting square-root expression.
  have hfloor_le :
      Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) ≤ Real.sqrt (Knorm ^ 2 / δ) := by
    apply Real.sqrt_le_sqrt
    exact Nat.floor_le (by positivity : 0 ≤ Knorm ^ 2 / δ)
  have hscale_nonneg : 0 ≤ δ / Knorm := by
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hfloor_le hscale_nonneg
  calc
    δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm)
        = (δ / Knorm) * Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) := by ring
    _ ≤ (δ / Knorm) * Real.sqrt (Knorm ^ 2 / δ) := hscaled
    _ = Real.sqrt δ := by
          have hsqrtδ_ne : Real.sqrt δ ≠ 0 := Real.sqrt_ne_zero'.2 hδ
          rw [Real.sqrt_div (sq_nonneg Knorm), Real.sqrt_sq hKnorm.le]
          calc
            (δ / Knorm) * (Knorm / Real.sqrt δ) = δ / Real.sqrt δ := by
              field_simp [hKnorm.ne', hsqrtδ_ne]
            _ = Real.sqrt δ := by
              apply (div_eq_iff hsqrtδ_ne).2
              simpa [sq, mul_comm] using (Real.sq_sqrt hδ.le).symm

/-- For a positive scale `Knorm`, the natural-floor stopping index
`⌊Knorm ^ 2 / δ⌋₊` tends to infinity as `δ` tends to zero from above. -/
theorem tendsto_natFloor_sq_div_nhdsGT_zero
    {Knorm : ℝ} (hKnorm : 0 < Knorm) :
    Tendsto
      (fun δ : ℝ ↦ ⌊Knorm ^ 2 / δ⌋₊)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      atTop := by
  -- Transport `δ → 0+` to `δ⁻¹ → +∞`, then multiply by the positive constant `‖K‖^2`.
  have hdiv : Tendsto (fun δ : ℝ ↦ Knorm ^ 2 / δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (pow_pos hKnorm 2)
  exact tendsto_nat_floor_atTop.comp hdiv

/-- For a positive scale `Knorm`, the noise multiplier
`δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm)` tends to zero as
`δ` tends to zero from above. -/
theorem tendsto_mul_sqrt_natFloor_sq_div_nhdsGT_zero
    {Knorm : ℝ} (hKnorm : 0 < Knorm) :
    Tendsto
      (fun δ : ℝ ↦
        δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (0 : ℝ)) := by
  -- Squeeze the displayed expression between `0` and `√δ` on the right neighborhood of `0`.
  have hsqrt :
      Tendsto (fun δ : ℝ ↦ Real.sqrt δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left inf_le_left
    simpa only [Real.sqrt_zero] using hid.sqrt
  have h_nonneg :
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    positivity
  have h_bound :
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        δ * (Real.sqrt (⌊Knorm ^ 2 / δ⌋₊ : ℝ) / Knorm) ≤ Real.sqrt δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_sqrt_natFloor_sq_div_le_sqrt hKnorm hδ
  exact tendsto_const_nhds.squeeze' hsqrt h_nonneg h_bound

end Real
