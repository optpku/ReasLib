/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Lower bounds for quasi-Newton estimating values

The optimal values of the estimating functions satisfy a scalar recurrence. When
each quadratic gradient loss is a fraction `δ` of the weighted transformed
objective value, the value after `k` steps is bounded below by `1 - δ` times
the sum of the first `k` weighted values, provided the initial value is nonnegative.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 7.
-/

public section

open scoped BigOperators

namespace QuasiNewton

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

-- Proof sketch: argue by induction on `k`. The base case is `hzero`, since the sum over
-- `Finset.range 0` is zero. For the induction step, apply `hupdate` at stage `k`, substitute the
-- progress identity `hprogress k` to rewrite the quadratic loss term as `δ a_k \hat f(x_k)`, and
-- then combine the inductive lower bound with the decomposition of the sum over
-- `Finset.range (k + 1)`.

/-- The scalar optimal values `ψStar` of quasi-Newton estimating functions are bounded below
by `(1 - δ)` times the prefix sum of the weighted transformed objective values `a i * hatF i`.
The initial optimal value is nonnegative, and the one-step lower recursion adds `a i * hatF i`
and subtracts the quadratic loss determined by the squared dual gradient norm `dualGradNormSq i`.
The progress identity equates this loss with `δ * a i * hatF i`. -/
theorem estimatingValue_lower_bound
    (ψStar a hatF dualGradNormSq : ℕ → α) (δ : α)
    (hzero : 0 ≤ ψStar 0)
    (hupdate :
      ∀ k : ℕ,
        ψStar (k + 1) ≥
          ψStar k + a k * hatF k - (1 / 2 : α) * (a k) ^ (2 : ℕ) * dualGradNormSq k)
    (hprogress :
      ∀ k : ℕ,
        (1 / 2 : α) * (a k) ^ (2 : ℕ) * dualGradNormSq k = δ * a k * hatF k)
    (k : ℕ) :
    ψStar k ≥ (1 - δ) * (∑ i ∈ Finset.range k, a i * hatF i) := by
  induction k with
  | zero =>
      simpa using hzero
  | succ k ih =>
      have hstep :
          ψStar (k + 1) ≥ ψStar k + (1 - δ) * (a k * hatF k) := by
        have hupdate' := hupdate k
        rw [hprogress k] at hupdate'
        nlinarith
      have hsum :
          ψStar (k + 1) ≥
            (1 - δ) * (∑ i ∈ Finset.range k, a i * hatF i) + (1 - δ) * (a k * hatF k) := by
        nlinarith
      simpa [Finset.sum_range_succ, mul_add, add_comm, add_left_comm, add_assoc] using hsum

end QuasiNewton
