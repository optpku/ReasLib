/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Constrained
public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Analysis.InnerProductSpace.StrongDual
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Conditional gradient on the closed unit ball

Minimizers of the linearized objective over the closed unit ball are the points at
which the negative gradient functional attains its maximum. A nonzero gradient gives
the normalized negative gradient as the unique minimizer. When the gradient vanishes,
every point of the ball minimizes the linearization. At a feasible point, the gap is
the gradient paired with the point plus the gradient norm.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section
noncomputable section
universe u
open InnerProductSpace (toDualMap)
open Metric
open scoped Gradient
namespace ReasLib.Optimization.Algorithms.ConditionalGradient.UnitBall

section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Local declaration justification (source-local notation): the closed unit ball is the fixed feasible set of this owner and this short name keeps theorem statements readable.
local notation "B" => closedBall (0 : E) 1

/-- The unit-ball conditional-gradient argmin is the primal-counterpart set of the negative gradient functional. -/
theorem unit_ball_argmin_iff_mem_primalCounterparts
    {f : E → ℝ} {x p : E} :
    p ∈ generalized_conditional_gradient_argmin f (extendedIndicator B) x ↔
      p ∈ primalCounterparts (toDualMap ℝ E (-∇ f x)) := by
  have hargmin :
      p ∈ generalized_conditional_gradient_argmin f (extendedIndicator B) x ↔
        p ∈ B ∧ IsMinOn (fun q ↦ inner ℝ q (∇ f x)) B p := by
    have hB_nonempty : Set.Nonempty B := by
      refine ⟨0, ?_⟩
      simp
    have hbridge :=
      @mem_generalized_conditional_gradient_argmin_extendedIndicator_iff
        E _ _ _ (fun y ↦ ((f y : ℝ) : EReal)) B hB_nonempty x p
    simpa using hbridge
  calc
    p ∈ generalized_conditional_gradient_argmin f (extendedIndicator B) x ↔
        p ∈ B ∧ IsMinOn (fun q ↦ inner ℝ q (∇ f x)) B p := hargmin
    _ ↔ p ∈ primalCounterparts (toDualMap ℝ E (-∇ f x)) := by
      rw [mem_Λ_iff]
      constructor
      · rintro ⟨hpB, hpmin⟩
        refine ⟨hpB, ?_⟩
        rw [isMinOn_iff] at hpmin
        rw [isMaxOn_iff]
        intro q hq
        have hq_le : inner ℝ p (∇ f x) ≤ inner ℝ q (∇ f x) := hpmin q hq
        have hneg_le : -inner ℝ q (∇ f x) ≤ -inner ℝ p (∇ f x) := neg_le_neg hq_le
        simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hneg_le
      · rintro ⟨hpB, hpmax⟩
        refine ⟨hpB, ?_⟩
        rw [isMaxOn_iff] at hpmax
        rw [isMinOn_iff]
        intro q hq
        have hq_le :
            (toDualMap ℝ E (-∇ f x)) q ≤ (toDualMap ℝ E (-∇ f x)) p := hpmax q hq
        have hneg_le : -((toDualMap ℝ E (-∇ f x)) p) ≤ -((toDualMap ℝ E (-∇ f x)) q) := neg_le_neg hq_le
        simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hneg_le

/-- The conditional-gradient gap for the closed unit ball equals the gradient pairing plus its norm. -/
theorem unit_ball_gap_eq_inner_gradient_add_norm
    (f : E → ℝ) {x : E} (hx : x ∈ B) :
    generalized_conditional_gradient_norm f (extendedIndicator B) x =
      ((inner ℝ (∇ f x) x + ‖∇ f x‖ : ℝ) : EReal) := by
  let p : E := -((‖∇ f x‖)⁻¹ • ∇ f x)
  have hp_argmin : p ∈ generalized_conditional_gradient_argmin f (extendedIndicator B) x := by
    rw [unit_ball_argmin_iff_mem_primalCounterparts]
    exact (by
      by_cases h : ∇ f x = 0
      · rw [primalCounterparts_eq_closedBall_of_eq_zero]
        · simp [p, h]
        · simp [h]
      · rw [primalCounterparts_toDualMap_eq_singleton_normalized (by simpa using h)]
        simp [p, Set.mem_singleton_iff, norm_neg])
  have hp_primal : p ∈ primalCounterparts (toDualMap ℝ E (-∇ f x)) := by
    rw [show p = -((‖∇ f x‖)⁻¹ • ∇ f x) by rfl]
    by_cases h : ∇ f x = 0
    · rw [primalCounterparts_eq_closedBall_of_eq_zero]
      · simp [h]
      · simp [h]
    · rw [primalCounterparts_toDualMap_eq_singleton_normalized (by simpa using h)]
      simp [Set.mem_singleton_iff, norm_neg]
  have hpB : p ∈ B := (mem_Λ_iff.mp hp_primal).1
  have hgap : inner ℝ (∇ f x) (x - p) = inner ℝ (∇ f x) x + ‖∇ f x‖ := by
    calc
      inner ℝ (∇ f x) (x - p) = inner ℝ (∇ f x) (x + ((‖∇ f x‖)⁻¹ • ∇ f x)) := by simp [p, sub_eq_add_neg]
      _ = inner ℝ (∇ f x) x + inner ℝ (∇ f x) ((‖∇ f x‖)⁻¹ • ∇ f x) := by rw [inner_add_right]
      _ = inner ℝ (∇ f x) x + ‖∇ f x‖ := by
              by_cases h : ∇ f x = 0
              · simp [h]
              · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
                field_simp
  calc
    generalized_conditional_gradient_norm f (extendedIndicator B) x = generalized_conditional_gradient_gap_objective f (extendedIndicator B) x p := by exact generalized_conditional_gradient_norm_eq_of_mem_argmin hp_argmin
    _ = ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + extendedIndicator B x - extendedIndicator B p := by rw [generalized_conditional_gradient_gap_objective_apply]
    _ = ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) := by simp [extendedIndicator, hx, hpB]
    _ = ((inner ℝ (∇ f x) x + ‖∇ f x‖ : ℝ) : EReal) := by rw [hgap]

end
end ReasLib.Optimization.Algorithms.ConditionalGradient.UnitBall
