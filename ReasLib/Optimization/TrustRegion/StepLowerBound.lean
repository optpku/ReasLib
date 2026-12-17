/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.TrustRegion.PenaltyModel
public import ReasLib.Optimization.TrustRegion.NullSpaceDecrease

/-!
# Lower bounds for steps in a penalty model

On steps shorter than the reciprocal of the curvature bound, the predicted
reduction is at most linear in the step norm. A lower bound on the normalised
radius then transfers a decrease estimate to the length of the trial step.
-/

public section

open scoped RealInnerProductSpace

namespace TrustRegion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Lipschitz penalty composed with a linearised constraint contributes
at most `|σ| * L * K` times the step norm. -/
theorem predicted_le_of_small_step {g d : E} {c : F}
    {B : E →L[ℝ] E} {J : E →L[ℝ] F} {ν : F → ℝ} {K L M p σ : ℝ}
    (hl : 0 ≤ L) (hn : ∀ u v, |ν u - ν v| ≤ L * ‖u - v‖)
    (hg : ‖g‖ ≤ K) (hj : ‖J‖ ≤ K) (hb : ‖B‖ ≤ M)
    (hd : M * ‖d‖ ≤ 1)
    (hp : p = -(⟪g, d⟫ + 1 / 2 * ⟪d, B d⟫) + σ * (ν c - ν (c + J d))) :
    p ≤ (1 + K + |σ| * L * K) * ‖d‖ := by
  have hb' := ((B.le_opNorm d).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans hd
  have hq := (abs_real_inner_le_norm d (B d)).trans (mul_le_of_le_one_right (norm_nonneg _) hb')
  have hg' := (abs_real_inner_le_norm g d).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hj' := (J.le_opNorm d).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  have hν := hn c (c + J d)
  rw [show c - (c + J d) = -(J d) by abel, norm_neg] at hν
  have hσ := (le_abs_self (σ * (ν c - ν (c + J d))))
  rw [abs_mul] at hσ
  have ht := hσ.trans
    (mul_le_mul_of_nonneg_left (hν.trans (mul_le_mul_of_nonneg_left hj' hl)) (abs_nonneg _))
  rw [hp]
  linarith only [ht, (neg_le_abs _).trans hg', (neg_le_abs _).trans hq, norm_nonneg d]

/-- Uniform control from below of both the radius and the predicted decrease
forces a positive normalised step length. -/
theorem step_lower_bound {τ M d Δ p c C : ℝ} (hM : 0 < M)
    (hc : 0 < c) (hC : 0 < C) (hτ : τ ≤ 1) (hΔ : τ / M ≤ Δ)
    (hp : c * min Δ (1 / M) ≤ p) (hu : M * d ≤ 1 → p ≤ C * d) :
    min 1 (c * τ / C) / M ≤ d := by
  by_cases h : 1 / M ≤ d
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hM.le).trans h
  have hd := (le_div_iff₀ hM).mp (not_le.mp h).le
  have hp' := (mul_le_mul_of_nonneg_left
    (le_min hΔ (div_le_div_of_nonneg_right hτ hM.le)) hc.le).trans
      (hp.trans (hu (by rwa [mul_comm])))
  refine (div_le_div_of_nonneg_right (min_le_right _ _) hM.le).trans ?_
  rw [div_right_comm, div_le_iff₀ hC, mul_div_assoc, mul_comm d]
  exact hp'

end TrustRegion
