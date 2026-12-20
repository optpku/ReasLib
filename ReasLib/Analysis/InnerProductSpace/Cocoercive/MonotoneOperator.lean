/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Cocoercive
public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator
import ReasLib.Analysis.InnerProductSpace.Cocoercive.Residual
import Mathlib.Analysis.Normed.MulAction

/-!
# Monotone operators from cocoercive maps

A cocoercive map on a subset of a real inner product space defines a
monotone singleton-valued operator. In particular, when `T` is nonexpansive
and `|α| ≤ 1`, the map `x ↦ x + α • T x` defines a monotone operator
because it is the cocoercive residual of `-α • T`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

public section

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The singleton-valued operator associated with a cocoercive map on a subset of a real inner
product space is monotone. -/
theorem ofFunction_isMonotone_of_cocoerciveOn {β : ℝ} {D : Set H} {T : D → H}
    (hT : CocoerciveOn β D T) : (ofFunction D T).IsMonotone := by
  exact ofFunction_isMonotone_iff.2 hT.monotone

/-- If `T : D → H` is nonexpansive on a subset of a real inner product space and
`α ∈ [-1, 1]`, then the singleton-valued operator associated with
`x ↦ (x : H) + α • T x` is monotone. -/
theorem ofFunction_id_add_smul_isMonotone_of_nonexpansive
    {D : Set H} (T : D → H) (hT : LipschitzWith 1 T) {α : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    (ofFunction D (fun x : D ↦ (x : H) + α • T x)).IsMonotone := by
  have hα_abs : |α| ≤ 1 := by
    simpa only [abs_le, Set.mem_Icc] using hα
  have hα_norm : ‖-α‖ ≤ 1 := by
    simpa only [norm_neg, Real.norm_eq_abs] using hα_abs
  have hα_nnnorm : ‖-α‖₊ ≤ (1 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, NNReal.coe_one] using hα_norm
  have hScaled : LipschitzWith 1 (fun x : D ↦ (-α) • T x) := by
    refine ((lipschitzWith_smul (-α)).comp hT).weaken ?_
    simpa only [mul_one] using hα_nnnorm
  have hCoco :
      CocoerciveOn (1 / 2 : ℝ) D (residualMap D (fun x : D ↦ (-α) • T x)) :=
    (CocoerciveOn.lipschitzWith_one_iff_residualMap_half _).mp hScaled
  have hResidualMap :
      residualMap D (fun x : D ↦ (-α) • T x) = fun x : D ↦ (x : H) + α • T x := by
    funext x
    simp only [residualMap, neg_smul, sub_eq_add_neg, neg_neg]
  rw [← hResidualMap]
  exact ofFunction_isMonotone_of_cocoerciveOn hCoco

end SetValuedOperator
