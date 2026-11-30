module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

/-- The accumulated weights of a real sequence `a`, with
`A_t = ∑_{k=0}^t a_k` at index `t`. -/
def accumulatedWeights (a : ℕ → ℝ) : ℕ → ℝ :=
  fun t ↦ ∑ k ∈ Finset.range (t + 1), a k

/-- The accumulated weight at index `t` is the sum of `a k` from `k = 0` through `t`. -/
theorem accumulatedWeights_apply
    (a : ℕ → ℝ) (t : ℕ) :
    accumulatedWeights a t = ∑ k ∈ Finset.range (t + 1), a k := rfl

/-- The normalized coefficient at index `t` is the next weight `a (t + 1)` divided by
the accumulated weight through index `t + 1`. -/
def weightCoefficient (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  a (t + 1) / accumulatedWeights a (t + 1)

/-- The coefficient at index `t` expands to the ratio of the next weight to the
accumulated weight through index `t + 1`. -/
theorem weightCoefficient_apply
    (a : ℕ → ℝ) (t : ℕ) :
    weightCoefficient a t = a (t + 1) / accumulatedWeights a (t + 1) := rfl

end
