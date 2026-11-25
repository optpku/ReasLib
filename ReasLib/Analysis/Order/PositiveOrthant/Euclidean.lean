module

/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Order.PositiveOrthant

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
