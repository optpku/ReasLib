/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Pointwise estimation error

For continuous linear forward and reconstruction operators between real normed spaces,
the estimation error is the reconstruction of the noisy data minus the true input.
-/

public section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The estimation error is the reconstruction error produced by applying `R` to noisy data
`K fTrue + noise`. -/
@[expose]
def estimationError (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (noise : F) : H :=
  R (K fTrue + noise) - fTrue

/-- The estimation error equals the reconstruction of `K fTrue + noise` minus `fTrue`. -/
theorem estimationError_def (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (noise : F) :
    estimationError R K fTrue noise = R (K fTrue + noise) - fTrue := by
  rfl

end FilterRegularization
