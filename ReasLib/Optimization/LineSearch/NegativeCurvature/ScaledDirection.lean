/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods,
Section 3.5, Theorem 3.5.11 and the scaled negative-curvature direction on page 163.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
import ReasLib.Analysis.Normed.Convergence
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

/-!
# Negative-curvature directions scaled by the square root of curvature

The squared direction norm is comparable to the negative part of the least eigenvalue,
with a possible cap at one in the lower bound. Vanishing model curvature then forces both
the negative part and the direction to vanish. This also gives vanishing increments for
a second-order line search with bounded step sizes.
-/

public section

open Filter Topology

namespace NegativeCurvature

variable {E : Type*} [NormedAddCommGroup E]

/-- If a direction is scaled by the square root of the negative part of an eigenvalue,
then vanishing curvature along that direction controls both its length and the negative
part of the eigenvalue. Constants allow for rescaling, and clipping at one is permitted. -/
theorem tendsto_zero_of_scaled_curvature
    {d : ℕ → E} {μ : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hl : ∀ k, c * min 1 (max (-μ k) 0) ≤ ‖d k‖ ^ 2)
    (hu : ∀ k, ‖d k‖ ^ 2 ≤ C * max (-μ k) 0)
    (h : Tendsto (fun k => μ k * ‖d k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) ∧ Tendsto (fun k => max (-μ k) 0) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k => ‖d k‖ ^ 2) atTop (𝓝 0) := by
    refine Real.tendsto_zero_of_mul_norm_sq_le_storage
      (U := fun k => C * -(μ k * ‖d k‖ ^ 2)) zero_lt_one ?_ ?_
    · intro k
      rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
      rcases le_total 0 (-μ k) with hneg | hpos
      · have hk := hu k
        rw [max_eq_left hneg] at hk
        nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖d k‖)]
      · have hk := hu k
        rw [max_eq_right hpos, mul_zero] at hk
        rw [le_antisymm hk (sq_nonneg _)]
        simp
    · simpa using (h.neg.const_mul C)
  constructor
  · exact Real.tendsto_zero_of_mul_norm_sq_le_storage zero_lt_one
      (fun k => by simp) hsq
  · refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun k =>
      hb.trans_le (le_max_right _ _), ?_⟩
    intro b hb
    have hε := mul_pos hc (lt_min zero_lt_one hb)
    filter_upwards [hsq.eventually (gt_mem_nhds hε)] with k hk
    exact lt_of_not_ge fun hbk => hk.not_ge ((mul_le_mul_of_nonneg_left
      (min_le_min le_rfl hbk) hc.le).trans (hl k))

/-- Bounded step sizes and vanishing linear and quadratic directions give
asymptotic regularity of the second-order search path. -/
theorem tendsto_increments_of_bounded_steps [NormedSpace ℝ E]
    {x s d : ℕ → E} {α : ℕ → ℝ} {M : ℝ}
    (hstep : ∀ k, x (k + 1) = x k + α k • d k + (α k) ^ 2 • s k)
    (hb : ∀ k, ‖α k‖ ≤ M)
    (hs : Tendsto s atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k => x (k + 1) - x k) atTop (𝓝 0) := by
  have h₁ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ α) :=
    ⟨M, eventually_map.mpr (Eventually.of_forall hb)⟩
  have h₂ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => (α k) ^ 2) := by
    refine ⟨M ^ 2, eventually_map.mpr (Eventually.of_forall fun k => ?_)⟩
    simpa [Function.comp, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb k) 2
  simpa only [hstep, add_assoc, add_sub_cancel_left, add_zero] using
    (h₁.smul_tendsto_zero hd).add (h₂.smul_tendsto_zero hs)

end NegativeCurvature
