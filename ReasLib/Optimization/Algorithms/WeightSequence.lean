/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic

/-!
# Accumulated weights and normalized coefficients

For a real sequence `a`, this module defines the partial sums `Aₖ = ∑ᵢ₌₀ᵏ aᵢ`
and the coefficients `τₖ = aₖ₊₁ / Aₖ₊₁`. For positive weights satisfying
`aₖ₊₁² ≤ Aₖ₊₁`, the coefficient belongs to `[0, 1]` and its square is bounded
by `1 / Aₖ₊₁`.

The schedule `aₖ = (k + 1) / 2` satisfies the square bound and has
`Aₖ = (k + 1) (k + 2) / 4` and `τₖ = 2 / (k + 3)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
* Yurii Nesterov, *Smooth minimization of non-smooth functions*, Section 3.
-/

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
