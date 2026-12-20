/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralFilter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.Basic

/-!
# Tikhonov filters with power-law spectral decay

For positive scale `c` and parameter `α`, the mesh size `(α / c) ^ (1 / p)`
absorbs the ratio `α / c` when raised to the power `p`. This rescaling puts
the power-law Tikhonov denominator in terms of the rescaled mode.

For positive integer modes `k` with spectral value `c * k ^ (-p)`, the discrete
filter is `1 / (1 + (n * α / c) * k ^ p)`. The squared deviation from one,
weighted by the spectral value and a second decay factor `b * k ^ (-q)`,
has numerator proportional to `k ^ (p - q)`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

namespace Tikhonov

/-- For positive `α` and `c` and exponent `p > 1`, the `p`-th real power of
the rescaled step `(α / c) ^ (1 / p)` recovers the ratio `α / c`. -/
lemma rescaledStep_rpow
    {α c p : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) :
    (((α / c) ^ (1 / p)) ^ p) = α / c := by
  have hp_ne : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  simpa only [one_div] using Real.rpow_inv_rpow (div_pos hα hc).le hp_ne

/-- For positive `α` and `c` and exponent `p > 1`, the `p`-th real power of
the rescaled positive mode `i` is `(i : ℝ) ^ p` times the ratio `α / c`. -/
lemma rescaledMode_rpow
    {α c p : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) (i : ℕ+) :
    (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) = (i : ℝ) ^ p * (α / c) := by
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr i.2
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  -- Rewrite the mode power through `Real.mul_rpow`, then substitute the base
  -- ratio recovered by `rescaledStep_rpow`.
  calc
    (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)
        = (i : ℝ) ^ p * (((α / c) ^ (1 / p)) ^ p) := by
            rw [Real.mul_rpow hi_pos.le hstep_pos.le]
    _ = (i : ℝ) ^ p * (α / c) := by
          rw [rescaledStep_rpow hα hc hp]

/-- For positive `α` and `c`, exponent `p > 1`, and positive mode `i`, the
Tikhonov denominator `α + c i^{-p}` factors as `c i^{-p}` times one plus
the `p`-th real power of the mode rescaled by `(α / c) ^ (1 / p)`. -/
lemma powerLawDenominator_eq_rescaled
    {α c p : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) (i : ℕ+) :
    α + c * (i : ℝ) ^ (-p) =
      c * (i : ℝ) ^ (-p) *
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) := by
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr i.2
  have hi_cancel : (i : ℝ) ^ (-p) * (i : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add hi_pos, neg_add_cancel, Real.rpow_zero]
  have hscale_cancel : c * (α / c) = α := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ α hc.ne']
  have hfirst :
      c * (i : ℝ) ^ (-p) * ((i : ℝ) ^ p * (α / c)) = α := by
    -- Pull the `c` and `α / c` terms together, then cancel the mode powers.
    calc
      c * (i : ℝ) ^ (-p) * ((i : ℝ) ^ p * (α / c))
          = (c * (α / c)) * ((i : ℝ) ^ (-p) * (i : ℝ) ^ p) := by ring
      _ = α := by rw [hscale_cancel, hi_cancel, mul_one]
  -- Rewrite the standalone `α` term through the same rescaled mode factor.
  calc
    α + c * (i : ℝ) ^ (-p)
        = c * (i : ℝ) ^ (-p) * ((i : ℝ) ^ p * (α / c)) +
            c * (i : ℝ) ^ (-p) := by
              rw [hfirst]
    _ = c * (i : ℝ) ^ (-p) * (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) +
          c * (i : ℝ) ^ (-p) := by
            rw [rescaledMode_rpow hα hc hp i]
    _ = c * (i : ℝ) ^ (-p) *
          (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) := by
            ring

/-- For a positive scale `c` and positive integer mode `k`, the discrete Tikhonov
filter at the singular value `c * k ^ (-p)` is one divided by one plus the
scaled mode parameter `((n * α) / c) * k ^ p`. -/
lemma discreteTikhonov_powerLaw
    {n : ℕ} {α c p : ℝ} (h_c : 0 < c) (k : ℕ+) :
    SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) =
      1 / (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr k.2
  have hmode_pos : 0 < c * (k : ℝ) ^ (-p) :=
    mul_pos h_c (Real.rpow_pos_of_pos hk_pos _)
  have hpow : (k : ℝ) ^ (-p) * (k : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
  have hscale : c * (((n : ℝ) * α) / c) = (n : ℝ) * α := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ h_c.ne']
  have hterm :
      (c * (k : ℝ) ^ (-p)) * ((((n : ℝ) * α) / c) * (k : ℝ) ^ p) =
        (n : ℝ) * α := by
    calc
      _ = (c * (((n : ℝ) * α) / c)) * ((k : ℝ) ^ (-p) * (k : ℝ) ^ p) := by
            ring
      _ = _ := by rw [hpow, mul_one, hscale]
  have hfactor :
      c * (k : ℝ) ^ (-p) + (n : ℝ) * α =
        (c * (k : ℝ) ^ (-p)) * (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) := by
    rw [mul_add, mul_one, hterm]
  rw [SpectralFilter.discreteTikhonov_eq, hfactor]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ)
    (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) hmode_pos.ne'

/-- For positive `c` and `α`, the squared deviation of the discrete Tikhonov
filter from one at the singular value `c * k ^ (-p)` is
`((n * α) / c) ^ 2 * k ^ (2 * p)` divided by the square of
`1 + ((n * α) / c) * k ^ p`. -/
lemma discreteTikhonov_sub_one_sq_powerLaw
    {n : ℕ} {α c p : ℝ} (h_c : 0 < c) (h_alpha : 0 < α) (k : ℕ+) :
    (SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) - 1) ^ 2 =
      ((((n : ℝ) * α) / c) ^ 2 * (k : ℝ) ^ (2 * p)) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) ^ 2 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr k.2
  rw [discreteTikhonov_powerLaw h_c k]
  set τ : ℝ := ((n : ℝ) * α) / c
  set A : ℝ := τ * (k : ℝ) ^ p
  have hτ_nonneg : 0 ≤ τ := by
    dsimp [τ]
    positivity
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hden_ne : 1 + A ≠ 0 := by positivity
  have hlin : 1 / (1 + A) - 1 = -(A / (1 + A)) := by
    field_simp [hden_ne]
    ring
  have hkpow : ((k : ℝ) ^ p) ^ 2 = (k : ℝ) ^ (2 * p) := by
    rw [pow_two, ← Real.rpow_add hk_pos, ← two_mul]
  have hsq : A ^ 2 = τ ^ 2 * (k : ℝ) ^ (2 * p) := by
    dsimp [A]
    rw [mul_pow, hkpow]
  rw [hlin, neg_sq, div_pow, hsq]

/-- For positive `c` and `α`, multiplying the squared discrete Tikhonov filter
deviation at `c * k ^ (-p)` by the decay factors `c * k ^ (-p)` and
`b * k ^ (-q)` gives `(b * (n * α) ^ 2 / c) * k ^ (p - q)` divided by
the square of `1 + ((n * α) / c) * k ^ p`. -/
lemma discreteTikhonov_sub_one_sq_mul_decay_powerLaw
    {n : ℕ} {α b c p q : ℝ} (h_c : 0 < c) (h_alpha : 0 < α) (k : ℕ+) :
    (SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) - 1) ^ 2 *
        (c * (k : ℝ) ^ (-p)) * (b * (k : ℝ) ^ (-q)) =
      (b * ((n : ℝ) * α) ^ 2 / c) * (k : ℝ) ^ (p - q) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) ^ 2 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr k.2
  rw [discreteTikhonov_sub_one_sq_powerLaw h_c h_alpha k]
  set τ : ℝ := ((n : ℝ) * α) / c
  have hpow :
      (k : ℝ) ^ (2 * p) * ((k : ℝ) ^ (-p) * (k : ℝ) ^ (-q)) =
        (k : ℝ) ^ (p - q) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
    rw [show 2 * p + (-p + -q) = p - q by ring]
  have hscale : τ ^ 2 * c * b = b * ((n : ℝ) * α) ^ 2 / c := by
    dsimp [τ]
    field_simp [h_c.ne']
  calc
    (τ ^ 2 * (k : ℝ) ^ (2 * p) / (1 + τ * (k : ℝ) ^ p) ^ 2) *
        (c * (k : ℝ) ^ (-p)) * (b * (k : ℝ) ^ (-q)) =
      (τ ^ 2 * c * b) * ((k : ℝ) ^ (2 * p) * ((k : ℝ) ^ (-p) * (k : ℝ) ^ (-q))) /
        (1 + τ * (k : ℝ) ^ p) ^ 2 := by ring
    _ = _ := by rw [hpow, hscale]

/-- On the algebraic singular-value mode, the
complement of the discrete Tikhonov filter is the rational profile that drives
the GCV denominator trace. -/
lemma oneSubDiscreteTikhonov_eq_modeProfile
    {n : ℕ} {α c p : ℝ} (h_c : 0 < c) (h_alpha : 0 < α) (k : ℕ+) :
    1 - SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) =
      ((((n : ℝ) * α) / c) * (k : ℝ) ^ p) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) := by
  set A : ℝ := (((n : ℝ) * α) / c) * (k : ℝ) ^ p
  have hden_ne : 1 + A ≠ 0 := by
    -- Positivity of `α`, `c`, and the mode index keeps the rational profile
    -- denominator away from zero.
    dsimp [A]
    positivity
  -- Rewrite the filter itself to the exact mode profile before simplifying
  -- its complement.
  rw [discreteTikhonov_powerLaw h_c k]
  change 1 - 1 / (1 + A) = A / (1 + A)
  field_simp [hden_ne]
  ring

end Tikhonov
