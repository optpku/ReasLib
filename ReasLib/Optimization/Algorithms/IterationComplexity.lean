module

public import Mathlib.Analysis.Real.Sqrt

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
