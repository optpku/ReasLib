/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Predicted reduction and radius estimates for null-space trust regions

These scalar bounds use both the normal and tangential parts of the trial.
Reference: Sun and Yuan, Optimization Theory and Methods, §13.4.
-/

public section

namespace TrustRegion

/-- Bound the smaller of the trust radius and reciprocal Hessian bound when
the stopping residual exceeds a fixed threshold. The normal step is bounded
by P times the constraint violation. The reduced gradient may contain the
shift by the normal step. -/
theorem nullSpace_decrease {δ P a b : ℝ} (hδ : 0 < δ) (hP : 1 ≤ P)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {x y d Δ M p : ℝ},
      0 ≤ x → 0 ≤ d → d ≤ P * x → 0 ≤ Δ → 1 ≤ M →
      δ ≤ x + y + M * d →
      a * min x (Δ / P) ≤ p →
      b * min y 1 * min (Real.sqrt (Δ ^ 2 - d ^ 2)) (y / M) ≤ p →
      c * min Δ (1 / M) ≤ p := by
  let t := min δ 1 / (4 * P)
  have hp : 0 < P := by linarith
  have ht : 0 < t := by unfold t; positivity
  have htp : P * t = min δ 1 / 4 := by unfold t; field_simp
  have ht1 : t ≤ P * t := le_mul_of_one_le_left ht.le hP
  have ht2 : P * t ≤ 1 / 4 := by rw [htp]; gcongr; exact min_le_right _ _
  have ht3 : P * t ≤ δ / 4 := by rw [htp]; gcongr; exact min_le_left _ _
  refine ⟨min (a * t) (b * t * t), by positivity, ?_⟩
  intro x y d Δ M p hx hd hd' hΔ hM he hc hg
  let u := min Δ (1 / M)
  have hpos : 0 < M := by linarith
  have hu : 0 ≤ u := le_min hΔ (by positivity)
  have huΔ : u ≤ Δ := min_le_left _ _
  have hum : u * M ≤ 1 := (le_div_iff₀ hpos).mp (min_le_right _ _)
  have hu1 : u ≤ 1 := (le_mul_of_one_le_right hu hM).trans hum
  have htu : P * (t * u) ≤ Δ / 4 := by
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right ht2 hu]
  by_cases h : t * u ≤ x
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hu).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (le_min h ?_) ha.le).trans hc
    rw [le_div_iff₀ hp]
    linarith
  have hdΔ : d ≤ Δ / 4 := hd'.trans ((mul_le_mul_of_nonneg_left (not_le.mp h).le hp.le).trans htu)
  have hdm : M * d ≤ δ / 4 := by
    calc
      _ ≤ M * (P * (t * u)) := mul_le_mul_of_nonneg_left
        (hd'.trans (mul_le_mul_of_nonneg_left (not_le.mp h).le hp.le)) hpos.le
      _ = P * t * (u * M) := by ring
      _ ≤ P * t := mul_le_of_le_one_right (by positivity) hum
      _ ≤ _ := ht3
  have hxδ : x ≤ δ / 4 := (not_le.mp h).le.trans
    ((mul_le_of_le_one_right ht.le hu1).trans (ht1.trans ht3))
  have hty : t ≤ y := by linarith
  have hy1 : t ≤ min y 1 := le_min hty (by linarith)
  have hys : t * u ≤ Real.sqrt (Δ ^ 2 - d ^ 2) := by
    have htd : t * u ≤ Δ / 4 := (le_mul_of_one_le_left (by positivity) hP).trans htu
    apply Real.le_sqrt_of_sq_le
    nlinarith [pow_le_pow_left₀ (mul_nonneg ht.le hu) htd 2,
      pow_le_pow_left₀ hd hdΔ 2]
  have hym : t * u ≤ y / M := by
    rw [le_div_iff₀ hpos, mul_assoc]
    exact (mul_le_of_le_one_right ht.le hum).trans hty
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hy1 hb.le) (le_min hys hym)
    (by positivity) (by have := ht.trans_le hy1; positivity)).trans hg

/-- If the ratio fails the high-ratio test, the quadratic model-error bound
forces a lower bound on the step at the reciprocal-curvature scale. -/
theorem low_ratio_step {M d Δ p v β c C : ℝ}
    (hM : 0 < M) (hd : 0 ≤ d) (hdΔ : d ≤ Δ)
    (hc : 0 < c) (hC : 0 < C) (hb : β < 1)
    (hp : c * min Δ (1 / M) ≤ p) (hp0 : 0 < p)
    (hv : |v - p| ≤ C * M * d ^ 2) (hr : v / p < β) :
    min 1 ((1 - β) * c / C) / M ≤ d := by
  have hlow : (1 - β) * p < C * M * d ^ 2 := by
    have hl := (div_lt_iff₀ hp0).mp hr
    linarith [(neg_le_abs (v - p)).trans hv]
  by_cases h : 1 / M ≤ d
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hM.le).trans h
  have hdpos : 0 < d := by
    by_contra! hneg
    rw [hneg.antisymm hd] at hlow
    exact (not_lt_of_ge (mul_pos (sub_pos.mpr hb) hp0).le) (by simpa using hlow)
  have hmin := le_min hdΔ (not_le.mp h).le
  have h1 := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hmin hc.le).trans hp) (sub_nonneg.mpr hb.le)).trans hlow.le
  refine (div_le_div_of_nonneg_right (min_le_right _ _) hM.le).trans ?_
  rw [div_le_iff₀ hM, div_le_iff₀ hC]
  apply le_of_mul_le_mul_right _ hdpos
  linarith

/-- Carry a positive normalised radius bound through either radius update. -/
theorem normalized_radius_next {M N Δ Δ' v d p β b c C τ : ℝ}
    (hM : 0 < M) (hN : M ≤ N) (hd : 0 ≤ d) (hdΔ : d ≤ Δ)
    (hc : 0 < c) (hC : 0 < C) (hb : β < 1) (hb' : 0 < b)
    (hp : c * min Δ (1 / M) ≤ p) (hp0 : 0 < p)
    (hv : |v - p| ≤ C * M * d ^ 2)
    (hupdate : if v / p < β then b * d ≤ Δ' else Δ ≤ Δ')
    (hτ : 0 < τ) (ht : τ ≤ b * min 1 ((1 - β) * c / C)) (hprev : τ / M ≤ Δ) :
    τ / N ≤ Δ' := by
  refine (div_le_div_of_nonneg_left hτ.le hM hN).trans ?_
  split at hupdate
  · rename_i hr
    refine (div_le_div_of_nonneg_right ht hM.le).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (low_ratio_step hM hd hdΔ hc hC hb hp hp0 hv hr) hb'.le).trans hupdate
  · exact hprev.trans hupdate

end TrustRegion
