/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# When the increments of a quadratic search path vanish

With nonnegative step sizes and an acute or right angle between the
directions, neither displacement can cancel the other. The equivalence
does not require bounded step sizes.
-/

@[expose] public section

noncomputable section

namespace NegativeCurvature

open scoped RealInnerProductSpace

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x s d : ℕ → E} {α : ℕ → ℝ}

/-- Both contributions to the displacement are bounded by its full norm. -/
theorem displacement_bounds {a : ℝ} {u v : E} (ha : 0 ≤ a) (h : 0 ≤ ⟪u,v⟫) :
    ‖a • u‖ ≤ ‖a • u + a^2 • v‖ ∧ ‖a^2 • v‖ ≤ ‖a • u + a^2 • v‖ := by
  have hc : 0 ≤ ⟪a • u,a^2 • v⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    positivity
  constructor <;> rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real] <;>
    linarith [sq_nonneg ‖a • u‖, sq_nonneg ‖a^2 • v‖]

theorem increments_iff (hstep : ∀ k, x (k+1) = x k + α k • d k + (α k)^2 • s k)
    (ha : ∀ k, 0 ≤ α k) (h : ∀ k, 0 ≤ ⟪d k,s k⟫) :
    Tendsto (fun k => x (k+1) - x k) atTop (𝓝 0) ↔
      Tendsto (fun k => α k • d k) atTop (𝓝 0) ∧
      Tendsto (fun k => (α k)^2 • s k) atTop (𝓝 0) := by
  simp only [hstep, add_assoc, add_sub_cancel_left]
  constructor
  · intro ht
    have ht' := tendsto_zero_iff_norm_tendsto_zero.mp ht
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (displacement_bounds (ha k) (h k)).1) ht'),
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (displacement_bounds (ha k) (h k)).2) ht')⟩
  · rintro ⟨hu,hv⟩
    simpa using hu.add hv

/-- For unit directions the scalar step itself determines asymptotic regularity. -/
theorem unit_increments_iff (hstep : ∀ k, x (k+1) = x k + α k • d k + (α k)^2 • s k)
    (ha : ∀ k, 0 ≤ α k) (h : ∀ k, 0 ≤ ⟪d k,s k⟫)
    (hd : ∀ k, ‖d k‖ = 1) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => x (k+1) - x k) atTop (𝓝 0) ↔ Tendsto α atTop (𝓝 0) := by
  have ht : Tendsto (fun k => α k • d k) atTop (𝓝 0) ↔ Tendsto α atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_smul, hd, mul_one, Real.norm_of_nonneg (ha _)]
  rw [increments_iff hstep ha h, ht]
  exact and_iff_left_of_imp (fun hα => by simpa using (hα.pow 2).smul hs)

/-- This scalar test can be evaluated without computing the next objective value. -/
theorem increments_iff_weight (hstep : ∀ k, x (k+1) = x k + α k • d k + (α k)^2 • s k)
    (ha : ∀ k, 0 ≤ α k) (h : ∀ k, 0 ≤ ⟪d k,s k⟫) :
    Tendsto (fun k => x (k+1) - x k) atTop (𝓝 0) ↔
      Tendsto (fun k => (α k)^2 * (‖s k‖ + ‖d k‖^2)) atTop (𝓝 0) := by
  have he (k : ℕ) : (α k)^2 * (‖s k‖ + ‖d k‖^2) =
      ‖(α k)^2 • s k‖ + ‖α k • d k‖ ^ 2 := by
    rw [mul_add, norm_smul, norm_smul, Real.norm_of_nonneg (ha k),
      Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  rw [increments_iff hstep ha h, tendsto_zero_iff_norm_tendsto_zero,
    tendsto_zero_iff_norm_tendsto_zero (f := fun k => (α k)^2 • s k)]
  simp only [he]
  constructor
  · rintro ⟨hd,hs⟩
    simpa using hs.add (hd.pow 2)
  intro ht
  refine ⟨?_, squeeze_zero (fun _ => norm_nonneg _)
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) ht⟩
  have hs := squeeze_zero (fun k => sq_nonneg ‖α k • d k‖)
    (fun _ => le_add_of_nonneg_left (norm_nonneg _)) ht
  simpa using hs.sqrt

/-- From a decrease estimate quadratic in a nonnegative quantity b, relative
smallness of the actual decrease implies decay of the weighted quantity. -/
theorem weight_tendsto_of_decrease {b Δ : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hb : ∀ k, 0 ≤ b k)
    (hd : ∀ k, c * (α k)^2 * b k ^ 2 ≤ Δ k)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, Δ k ≤ ε * b k) :
    Tendsto (fun k => (α k)^2 * b k) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun k =>
    hr.trans_le (mul_nonneg (sq_nonneg _) (hb _)), fun r hr => ?_⟩
  filter_upwards [ht (c * r / 2) (by positivity)] with k hk
  rcases (hb k).eq_or_lt with hz|hz
  · rw [← hz, mul_zero]
    exact hr
  apply lt_of_mul_lt_mul_left _ hc.le
  apply lt_of_mul_lt_mul_right _ hz.le
  linarith only [hd k, hk, mul_pos (mul_pos hc hr) hz]

end NegativeCurvature
