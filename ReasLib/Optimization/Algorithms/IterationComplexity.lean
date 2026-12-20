/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform iteration bounds in the requested accuracy

These predicates express iteration complexity as a bound on a real-valued
iteration count for every accuracy `ε > 0`. One allows a fixed positive
multiple of `1 / ε²`. The other allows a fixed positive multiple of
`√(L / ε)` for a given parameter `L`.
-/

@[expose] public section

namespace Optimization

/-- The iteration count `iter eps` is uniformly bounded by a positive constant times
`1 / eps ^ 2` over all positive objective accuracies `eps`. -/
def HasInverseSquareIterationBound (iter : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ eps > 0, iter eps ≤ C / (eps ^ 2)

/-- The iteration count `iter eps` is uniformly bounded by a positive constant times
`Real.sqrt (L / eps)` over all positive objective accuracies `eps`. -/
def HasSqrtIterationBound (L : ℝ) (iter : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ eps > 0, iter eps ≤ C * Real.sqrt (L / eps)

end Optimization
