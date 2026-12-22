/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/Analysis/PeriodicLattice/EffectiveReals.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocals of positive natural numbers

The scale `1 / (n + 1)` starts at one and decreases to zero. The explicit
difference of successive terms determines the gap between nested levels.
For the limit, use `tendsto_one_div_add_atTop_nhds_zero_nat` from
`Mathlib.Analysis.SpecificLimits.Basic`.
-/

@[expose] public section

noncomputable section

namespace Real

/-- The reciprocal of the successor of `k`, regarded as a real number. -/
def invSucc (k : ℕ) : ℝ :=
  1 / (k + 1 : ℝ)

@[simp]
theorem invSucc_zero :
    invSucc 0 = 1 := by
  norm_num [invSucc]

theorem invSucc_pos (k : ℕ) :
    0 < invSucc k := by
  exact div_pos one_pos (by positivity)

theorem invSucc_le_one (k : ℕ) :
    invSucc k ≤ 1 := by
  unfold invSucc
  apply (div_le_one (by positivity)).2
  norm_num

theorem invSucc_succ_lt (k : ℕ) :
    invSucc (k + 1) < invSucc k := by
  unfold invSucc
  apply one_div_lt_one_div_of_lt
  · positivity
  · norm_num

theorem invSucc_sub_succ (k : ℕ) :
    invSucc k - invSucc (k + 1) =
      1 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
  unfold invSucc
  field_simp
  push_cast
  ring

theorem invSucc_strictAnti :
    StrictAnti invSucc := by
  exact strictAnti_nat_of_succ_lt invSucc_succ_lt

end Real
