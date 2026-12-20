/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

/-!
# TSVD benchmark truncation index

The truncation index at each sample size is the natural floor of a real power-law profile.
This module gives the index sequence and its pointwise formula.
-/

public section

noncomputable section

namespace TsvdEstimation

/-- The explicit truncated singular value decomposition (TSVD) benchmark truncation-index
sequence gives, at each sample size, the natural floor of a product of real powers. -/
@[expose] def optimalIndex (b c p q σ : ℝ) : ℕ → ℕ :=
  fun n ↦
    Nat.floor
      (((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))))

/-- The pointwise natural floor formula for the TSVD benchmark truncation index, valid for
all real parameters and all natural sample sizes. -/
theorem optimalIndex_def (b c p q σ : ℝ) (n : ℕ) :
    optimalIndex b c p q σ n =
      Nat.floor
        (((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))) := by
  rfl

end TsvdEstimation
