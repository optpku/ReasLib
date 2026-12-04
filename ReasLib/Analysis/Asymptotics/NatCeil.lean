/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Natural ceilings of inverse-square bounds

For a fixed real constant `C`, the natural ceiling of `C * ε⁻²` plus two
is `O(ε⁻²)` as `ε` tends to zero from above. Near zero the inverse square
absorbs the fixed overhead and the ceiling error. For negative `C`, the
natural ceiling is zero.
-/

public section

open Filter Topology
open scoped NNReal

namespace Asymptotics

/-- A natural ceiling of a fixed multiple of `ε⁻²`,
with two units of overhead, is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem natCeil_mul_inv_sq_add_two_isBigO (C : ℝ) :
    (fun ε : ℝ≥0 ↦ ((Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) + 2 : ℕ) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Near zero from the right, `ε⁻²` absorbs both the ceiling error and overhead.
  refine Asymptotics.IsBigO.of_bound (|C| + 3) ?_
  have hzeroLtOne : (0 : ℝ≥0) < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzeroLtOne)] with ε hεpos hεone
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast hεpos
  have hεrealOne : (ε : ℝ) ≤ 1 := by
    exact_mod_cast hεone.le
  have hinverse : 1 ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hεreal).2 hεrealOne
  have hinverseSq : 1 ≤ (ε : ℝ)⁻¹ ^ 2 := by nlinarith
  have hinverseSqNonneg : 0 ≤ (ε : ℝ)⁻¹ ^ 2 := sq_nonneg _
  -- The natural ceiling truncates negative coefficients, so split on the sign of `C`.
  by_cases hC : 0 ≤ C
  · have hargument : 0 ≤ C * (ε : ℝ)⁻¹ ^ 2 :=
      mul_nonneg hC hinverseSqNonneg
    have hceiling := Nat.ceil_lt_add_one hargument
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add,
      Nat.cast_ofNat, Real.norm_eq_abs, abs_of_nonneg hinverseSqNonneg,
      abs_of_nonneg hC]
    have hcoefficient : 0 ≤ C + 3 := by positivity
    nlinarith [mul_nonneg hcoefficient (sub_nonneg.mpr hinverseSq)]
  · have hargument : C * (ε : ℝ)⁻¹ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hinverseSqNonneg
    have hceiling : Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) = 0 :=
      Nat.ceil_eq_zero.mpr hargument
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [hceiling, Nat.zero_add, Nat.cast_ofNat, Real.norm_eq_abs,
      abs_of_nonneg htwo, Real.norm_eq_abs, abs_of_nonneg hinverseSqNonneg]
    have hcoefficient : 0 ≤ |C| + 3 := by positivity
    calc
      (2 : ℝ) ≤ |C| + 3 := by linarith [abs_nonneg C]
      _ = (|C| + 3) * 1 := (mul_one _).symm
      _ ≤ (|C| + 3) * (ε : ℝ)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left hinverseSq hcoefficient

end Asymptotics

end
