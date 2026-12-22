/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partial sums with an inclusive upper index

The sum through index `n` includes both the zeroth and the `n`th term.
The same convention applies to cumulative weights, averaged subgradient
steps and the partial sums in Hardy's Tauberian theorem.
-/

@[expose] public section

namespace Finset

variable {M : Type*} [AddCommMonoid M]

/-- The sum of a sequence from index zero through index `n`. -/
def sumThrough (a : ℕ → M) (n : ℕ) : M := ∑ i ∈ range (n + 1), a i

/-- The initial partial sum consists of just the first term. -/
@[simp] theorem sumThrough_zero (a : ℕ → M) : sumThrough a 0 = a 0 :=
  sum_range_one a

/-- Passing to the next partial sum adds the next term. -/
theorem sumThrough_succ (a : ℕ → M) (n : ℕ) :
    sumThrough a (n + 1) = sumThrough a n + a (n + 1) :=
  sum_range_succ a (n + 1)

end Finset
