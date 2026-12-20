/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.InverseProblems.Nullspace

/-!
# Error benchmark for truncated singular value decomposition

The asymptotic expected squared estimation-error benchmark adds a squared
nullspace component to a power-law term with an explicit real coefficient.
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

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The TSVD expected squared estimation-error benchmark adds the squared
nullspace component of `fTrue` for `K n` to the power-law term determined by
`b`, `c`, `p`, `q`, and `σ` at each data size `n`. -/
@[expose] def optimalErrorBenchmark
    (K : ℕ → H →L[ℝ] F) (fTrue : H)
    (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦
    ‖FilterRegularization.nullspaceComponent (K n) fTrue‖ ^ 2 +
      optimalErrorConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q)))

/-- At data size `n`, the TSVD benchmark is the sum of the squared nullspace
component for `K n` and the power of `σ ^ 2 / n` scaled by the error coefficient. -/
@[simp] theorem optimalErrorBenchmark_apply
    (K : ℕ → H →L[ℝ] F) (fTrue : H)
    (b c p q σ : ℝ) (n : ℕ) :
    optimalErrorBenchmark K fTrue b c p q σ n =
      ‖FilterRegularization.nullspaceComponent (K n) fTrue‖ ^ 2 +
        optimalErrorConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q))) :=
  rfl

end TsvdEstimation
