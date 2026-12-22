/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.PNat.Notation
public import ReasLib.Optimization.Algorithms.SPIDER

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

/-- For a horizon of at least two, the square of the SPIDER refresh period
covers the iteration horizon. -/
theorem iteration_le_refreshPeriod_sq (K : ℕ) (hK : 2 ≤ K) :
    K ≤ (refreshPeriod K : ℕ) * (refreshPeriod K : ℕ) := by
  have hsqrtNonneg := Real.sqrt_nonneg (K : ℝ)
  have hsqrtSquare := Real.sq_sqrt (Nat.cast_nonneg K)
  have hsqrtCeil := Nat.le_ceil (Real.sqrt K)
  have hceilNonneg :
      (0 : ℝ) ≤ (Nat.ceil (Real.sqrt K) : ℝ) := Nat.cast_nonneg _
  have hreal :
      (K : ℝ) ≤ (Nat.ceil (Real.sqrt K) : ℝ) * Nat.ceil (Real.sqrt K) := by
    nlinarith
  rw [refreshPeriod_coe K hK]
  exact_mod_cast hreal

/-- For a horizon of at least two, the SPIDER refresh period is at most
one plus the square root of the horizon. -/
theorem refreshPeriod_le_sqrt_add_one (K : ℕ) (hK : 2 ≤ K) :
    ((refreshPeriod K : ℕ) : ℝ) ≤ Real.sqrt K + 1 := by
  rw [refreshPeriod_coe K hK]
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg (K : ℝ))).le

/-- With nonnegative error-step weight, the rounded SPIDER inner batch is at
most twice the weight times the squared mean-square Lipschitz coefficient and
the refresh period, plus one. -/
theorem roundedInnerBatchSize_le_linear
    (errorStepWeight : ℝ) (meanSquareLipschitz : ℝ≥0) (Q : ℕ+)
    (hWeight : 0 ≤ errorStepWeight) :
    ((roundedInnerBatchSize errorStepWeight meanSquareLipschitz Q : ℕ) : ℝ) ≤
      2 * errorStepWeight * (meanSquareLipschitz : ℝ) ^ 2 * (Q : ℝ) + 1 := by
  let A : ℝ := 2 * errorStepWeight * (meanSquareLipschitz : ℝ) ^ 2
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hargument : 0 ≤ A * (Q : ℝ) := mul_nonneg hA (Nat.cast_nonneg (Q : ℕ))
  have hceiling := Nat.ceil_lt_add_one hargument
  have honeLe : (1 : ℝ) ≤ A * (Q : ℝ) + 1 := by
    linarith
  rw [roundedInnerBatchSize_coe, Nat.cast_max]
  apply max_le
  · simpa only [A, Nat.cast_one] using honeLe
  · dsimp only [A] at hceiling ⊢
    exact hceiling.le

/-- For a horizon of at least two, the ceiling-divided refresh count
is at most the refresh period itself. -/
theorem ceilDiv_le_refreshPeriod (K : ℕ) (hK : 2 ≤ K) :
    K ⌈/⌉ (refreshPeriod K : ℕ) ≤ (refreshPeriod K : ℕ) := by
  have hq : 0 < (refreshPeriod K : ℕ) := (refreshPeriod K).pos
  exact (ceilDiv_le_iff_le_mul hq).2 (iteration_le_refreshPeriod_sq K hK)

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-- A prefix of at most `K` steps has at most `K ⌈/⌉ q` refresh indices, including zero. -/
protected lemma Internal.refreshIndexCard_le_ceilDiv
    (L K q : ℕ) (hq : 0 < q) (hLK : L ≤ K) :
    ((Finset.range L).filter (fun k ↦ k % q = 0)).card ≤ K ⌈/⌉ q := by
  have hKq : K ≤ (K ⌈/⌉ q) * q := by
    simpa only [mul_comm] using (ceilDiv_le_iff_le_mul hq).mp (le_refl (K ⌈/⌉ q))
  have hcard : ((Finset.range L).filter (fun k ↦ k % q = 0)).card ≤
      (Finset.range (K ⌈/⌉ q)).card := by
    apply Finset.card_le_card_of_injOn (fun k ↦ k / q)
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      apply Finset.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hq]
      exact lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hk'.1) hLK) hKq
    · intro a ha b hb hab
      change a / q = b / q at hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have harepr := Nat.div_add_mod a q
      have hbrepr := Nat.div_add_mod b q
      calc
        a = q * (a / q) + a % q := harepr.symm
        _ = q * (a / q) := by rw [ha'.2, Nat.add_zero]
        _ = q * (b / q) := by rw [hab]
        _ = q * (b / q) + b % q := by rw [hb'.2, Nat.add_zero]
        _ = b := hbrepr
  simpa only [Finset.card_range] using hcard

end SPIDER

end
