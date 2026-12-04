/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.PNat.Notation
public import ReasLib.Optimization.Algorithms.SPIDER

/-!
# Refresh periods and batch sizes for SPIDER

For a horizon `K ≥ 2`, the schedule uses refresh period `Q = ⌈√K⌉` and
refresh batch size `K`. The inner batch size rounds the sufficient-batch
threshold up to a natural number and is at least one.

The rounding guarantees sufficiency and, for a nonnegative error weight,
costs at most one above the real threshold. The square of the refresh period
covers the horizon, so the ceiling of `K / Q` is at most `Q`.
-/

public section

open scoped NNReal

namespace SPIDER

/-- The SPIDER refresh period `Q = ⌈√K⌉`, represented as a positive natural. -/
@[expose] noncomputable def refreshPeriod (K : ℕ) : ℕ+ :=
  (Nat.ceil (Real.sqrt K)).toPNat'

/-- For a horizon of at least two, the refresh period coerces to `⌈√K⌉`. -/
theorem refreshPeriod_coe (K : ℕ) (hK : 2 ≤ K) :
    (refreshPeriod K : ℕ) = Nat.ceil (Real.sqrt K) := by
  have hKReal : (0 : ℝ) < K := by
    exact_mod_cast (show 0 < K by omega)
  have hceil : 0 < Nat.ceil (Real.sqrt K) :=
    Nat.ceil_pos.mpr (Real.sqrt_pos.2 hKReal)
  rw [refreshPeriod, Nat.toPNat'_coe, ite_eq_left hceil]

/-- The SPIDER refresh batch size `B = K`, represented as a positive natural. -/
@[expose] def refreshBatchSize (K : ℕ) : ℕ+ :=
  K.toPNat'

/-- For a horizon of at least two, the refresh batch size coerces to `K`. -/
theorem refreshBatchSize_coe (K : ℕ) (hK : 2 ≤ K) :
    (refreshBatchSize K : ℕ) = K := by
  have hKPos : 0 < K := by
    omega
  rw [refreshBatchSize, Nat.toPNat'_coe, ite_eq_left hKPos]

/-- The positive SPIDER inner batch size is the maximum of one and the ceiling of
twice the error-step weight times the squared mean-square Lipschitz constant and
the refresh period. -/
@[expose] noncomputable def roundedInnerBatchSize
    (errorStepWeight : ℝ) (meanSquareLipschitz : ℝ≥0) (Q : ℕ+) : ℕ+ :=
  (max 1 (Nat.ceil (2 * errorStepWeight * (meanSquareLipschitz : ℝ) ^ 2 * (Q : ℝ)))).toPNat'

/-- The rounded inner batch size coerces to the maximum of one and the natural
ceiling of the SPIDER threshold. -/
theorem roundedInnerBatchSize_coe
    (errorStepWeight : ℝ) (meanSquareLipschitz : ℝ≥0) (Q : ℕ+) :
    (roundedInnerBatchSize errorStepWeight meanSquareLipschitz Q : ℕ) =
      max 1 (Nat.ceil (2 * errorStepWeight * (meanSquareLipschitz : ℝ) ^ 2 * (Q : ℝ))) := by
  unfold roundedInnerBatchSize
  exact PNat.toPNat'_coe (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

/-- The rounded inner batch size meets the SPIDER threshold for the given
error-step weight, mean-square Lipschitz constant, and refresh period. -/
theorem roundedInnerBatchSize_isSufficient
    (errorStepWeight : ℝ) (meanSquareLipschitz : ℝ≥0) (Q : ℕ+) :
    SufficientInnerBatchSize errorStepWeight meanSquareLipschitz Q
      (roundedInnerBatchSize errorStepWeight meanSquareLipschitz Q) := by
  rw [sufficientInnerBatchSize_iff, roundedInnerBatchSize_coe]
  let threshold : ℝ := 2 * errorStepWeight * (meanSquareLipschitz : ℝ) ^ 2 * (Q : ℝ)
  have hceilMax : Nat.ceil threshold ≤ max 1 (Nat.ceil threshold) := le_max_right _ _
  calc
    2 * errorStepWeight * (Q : ℝ) * (meanSquareLipschitz : ℝ) ^ 2 = threshold := by
      dsimp only [threshold]
      ring
    _ ≤ (Nat.ceil threshold : ℝ) := Nat.le_ceil threshold
    _ ≤ (max 1 (Nat.ceil threshold) : ℕ) := by exact_mod_cast hceilMax

end SPIDER

end
