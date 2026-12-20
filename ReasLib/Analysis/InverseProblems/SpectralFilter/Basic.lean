/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Basic spectral filters

This module defines the scalar weights for truncated singular value decomposition
(TSVD) and Tikhonov regularization.
-/

public section

noncomputable section

namespace SpectralFilter

/-- The TSVD scalar filter `w_α(λ)` keeps the spectral component when `α ≤ λ`
and truncates it otherwise. -/
@[expose]
def tsvd (α lam : ℝ) : ℝ :=
  if α ≤ lam then 1 else 0

/-- The Tikhonov scalar filter `w_α(λ) = λ / (α + λ)`. -/
@[expose]
def tikhonov (α lam : ℝ) : ℝ :=
  lam / (α + lam)

end SpectralFilter
