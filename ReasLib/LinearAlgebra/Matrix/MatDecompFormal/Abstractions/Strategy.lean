/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.ReductionMethod
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.Transformation

/-!
# Reduction Strategy

This file defines `ReductionStrategy`, which combines a transformation and a reduction
into a complete induction step executable on matrices indexed by general row
and column types.
-/

namespace MatDecompFormal.Abstractions

/--
A reduction strategy for matrices over an arbitrary entry type `R`, with input
indices `ι` and `κ` and slice indices `ιs` and `κs`. The transformation goal
equals the reduction's sliceability predicate. Transformations do not increase
the input measure `μ`, and slicing an eligible matrix gives a subproblem
whose measure `μ_slice` is strictly less than the measure of that matrix.
-/
structure ReductionStrategy.{v} (ι κ ιs κs : Type*) (R : Type*) where
  /-- The transformation used to reach a sliceable state. -/
  transform : Transformation.{_, v} (Matrix ι κ R)
  /-- The reduction method used to decompose the problem. -/
  reduction : ReductionMethod ι κ ιs κs R
  /--
  Compatibility assertion: the transformation target `Goal` must be logically
  equivalent to the reduction method’s `IsSliceable` condition.
  -/
  goal_is_sliceable : transform.Goal = reduction.IsSliceable

  /-- Measure function for the original problem. -/
  μ : Matrix ι κ R → ℕ

  /-- Measure function for the sliced subproblem. -/
  μ_slice : Matrix ιs κs R → ℕ

  /--
  Measure monotonicity: transformations do not increase the measure, acting on
  the same matrix type.
  -/
  μ_mono :
    ∀ (A : Matrix ι κ R) (t : transform.T),
      μ (transform.apply t A) ≤ μ A

  /--
  Slice progress: the sliced measure, computed with μ_slice, is strictly smaller
  than the original problem measure, computed with μ.
  -/
  slice_progress :
    ∀ (A : Matrix ι κ R) (hA : reduction.IsSliceable A),
      μ_slice (reduction.slice A hA) < μ A

/-- A matrix `y` is reachable from `x` if it equals `x` or results from applying
one transformation parameter to `x`. -/
def ReductionStrategy.r {ι κ ιs κs R}
    (S : ReductionStrategy ι κ ιs κs R) (y x : Matrix ι κ R) : Prop :=
  (y = x) ∨ (∃ (t : S.transform.T), y = S.transform.apply t x)

/-- The input measure is nonincreasing when `y` is reachable from `x`. -/
theorem ReductionStrategy.measure_le_of_r {ι κ ιs κs R}
    (S : ReductionStrategy ι κ ιs κs R) {y x : Matrix ι κ R}
    (h : S.r y x) : S.μ y ≤ S.μ x := by
  rcases h with rfl | ⟨t, rfl⟩
  · exact le_rfl
  · exact S.μ_mono x t

/--
For nonempty input index types and a matrix `A` with measure above `μ_base`,
construct a matrix `B` with a sliceability proof `hB`, a reachability proof
`S.r B A`, and a proof that the measure of the slice at `hB` is strictly below
`S.μ A`. Choose `A` itself when the transformation goal holds, and apply the
parameter from the certified search otherwise.
-/
def ReductionStrategy.mk_reach {ι κ ιs κs R}
    (S : ReductionStrategy ι κ ιs κs R) (μ_base : ℕ)
    (_h_nonempty : Nonempty ι ∧ Nonempty κ)
    (A : Matrix ι κ R)
    (_h_mu_gt_base : S.μ A > μ_base)
    : Σ' (B : Matrix ι κ R),
        Σ' (hB : S.reduction.IsSliceable B),
          S.r B A ∧ S.μ_slice (S.reduction.slice B hB) < S.μ A := by
  match S.transform.decGoal A with
  | isTrue h_goal =>
    have hA_sliceable : S.reduction.IsSliceable A := by
      rw [← S.goal_is_sliceable]; exact h_goal
    exact ⟨A, hA_sliceable, Or.inl rfl, S.slice_progress A hA_sliceable⟩
  | isFalse h_goal =>
    let t := S.transform.find A h_goal
    let B := S.transform.apply t A
    have hB_sliceable : S.reduction.IsSliceable B := by
      rw [← S.goal_is_sliceable]; exact S.transform.find_spec A h_goal
    have hreach : S.r B A := Or.inr ⟨t, rfl⟩
    have hprog : S.μ_slice (S.reduction.slice B hB_sliceable) < S.μ B :=
      S.slice_progress B hB_sliceable
    exact ⟨B, hB_sliceable, hreach, lt_of_lt_of_le hprog (S.measure_le_of_r hreach)⟩

end MatDecompFormal.Abstractions
