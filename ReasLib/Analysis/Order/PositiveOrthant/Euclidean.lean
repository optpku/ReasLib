/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Order.PositiveOrthant

/-!
# Strictly positive Euclidean vectors

A vector in a finite real Euclidean space is strictly positive when every coordinate
is positive. For vectors indexed by `Fin n`, this condition is equivalent to membership
of the underlying coordinate function in the positive orthant.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 9.
-/

public section

namespace EuclideanSpace

/-- A finite Euclidean vector is strictly positive when every coordinate is positive. -/
@[expose] def IsStrictlyPositive {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ i, 0 < x i

/-- A Fin-indexed Euclidean vector is strictly positive exactly when its coordinate
function belongs to the positive orthant. -/
theorem isStrictlyPositive_iff_mem_positiveOrthant {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsStrictlyPositive x ↔ x.ofLp ∈ positiveOrthant n :=
  (mem_positiveOrthant_iff n (x := x.ofLp)).symm

end EuclideanSpace
