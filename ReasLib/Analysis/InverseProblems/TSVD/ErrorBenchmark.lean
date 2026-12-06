/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Error coefficient for truncated singular value decomposition

This module gives the real-valued coefficient and its closed form for the
asymptotic expected squared estimation-error benchmark.
-/

public section

noncomputable section

namespace TsvdEstimation

/-- The explicit asymptotic coefficient in the TSVD expected squared estimation-error benchmark,
as a function of the real parameters `b`, `c`, `p`, and `q`. -/
@[expose] def optimalErrorConstant (b c p q : ℝ) : ℝ :=
  ((p + q) / ((p + 1) * (q - 1))) * ((b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q)))

/-- The closed form for the TSVD benchmark error coefficient for all real parameters. -/
theorem optimalErrorConstant_def (b c p q : ℝ) :
    optimalErrorConstant b c p q =
      ((p + q) / ((p + 1) * (q - 1))) *
        ((b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q))) :=
  rfl

end TsvdEstimation
