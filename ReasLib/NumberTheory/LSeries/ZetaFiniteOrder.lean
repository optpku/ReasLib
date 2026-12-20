/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Complex.EntireOrder
public import ReasLib.NumberTheory.LSeries.ZetaStripBounds
public import ReasLib.Analysis.SpecialFunctions.Gamma.Bounds
public import ReasLib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Growth of the completed and pole-removed zeta functions

Reflect once to the right of the critical line. The same Abel estimate,
radius and Stirling scale control both entire functions. The logarithmic
factor is retained for counting zeros, and absorbed in a small power only
when passing to the order bound used by Hadamard factorization.
-/

@[expose] public section

open Complex Real

namespace riemannZeta

/-- Reflection preserves the completed function and changes the radius
by at most one. -/
private theorem reflect (z : ℂ) :
    ∃ w : ℂ, 1 / 2 ≤ w.re ∧ (w = z ∨ z = 1 - w) ∧
      completedRiemannZeta₀ w = completedRiemannZeta₀ z ∧
      ‖z‖ - 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 + ‖z‖ := by
  rcases le_total (1 / 2 : ℝ) z.re with hz | hz
  · exact ⟨z, hz, .inl rfl, rfl, by linarith, by linarith⟩
  refine ⟨1 - z, by simp; linarith, .inr (by ring), completedRiemannZeta₀_one_sub _, ?_, ?_⟩
  · simpa [norm_sub_rev] using norm_sub_norm_le z (1 : ℂ)
  · simpa using norm_sub_le (1 : ℂ) z

/-- A single radius and constant suffice outside the ball of radius three. -/
private theorem growth_outside :
    ∃ C > 0, ∀ z : ℂ, 3 ≤ ‖z‖ →
      let B := Real.exp (C * ((1 + ‖z‖) * Real.log (2 + ‖z‖)))
      ‖completedRiemannZeta₀ z‖ ≤ B ∧ ‖riemannZeta₁ z‖ ≤ B := by
  let C : ℝ := 2
  have hC : 0 < C := by norm_num [C]
  refine ⟨C + 6, by positivity, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, he, heq, hlo, hhi⟩ := reflect z
  let d := (1 + ‖z‖) * Real.log (2 + ‖z‖)
  have hd : 1 + ‖z‖ ≤ d := le_mul_of_one_le_right (by positivity)
    ((Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_three]))
  have hd₁ : 1 ≤ d := by linarith
  have hd₀ := zero_lt_one.trans_le hd₁
  have hw₀ : 0 < w.re := by linarith
  have hw₂ : 2 ≤ ‖w‖ := by linarith
  have hw₁ : 1 ≤ ‖w - 1‖ := by
    linarith [norm_sub_norm_le w 1, norm_one (α := ℂ)]
  have hwne : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw₂; linarith
  have hscale : (1 + ‖w‖) * Real.log (1 + ‖w‖) ≤ C * d := by
    unfold d C
    rw [← mul_assoc]
    have hl := Real.log_nonneg (show 1 ≤ 1 + ‖w‖ by linarith)
    exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith)) hl (by positivity)
  have hζ : ‖riemannZeta w‖ ≤ Real.exp (2 * d) :=
    (norm_riemannZeta_le_of_half_le_re hw hw₁).trans
      (le_trans (by linarith) (Real.le_exp_self _))
  have he₂ : 2 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have hG₀ : 1 ≤ ‖w‖ := by linarith
  change ‖completedRiemannZeta₀ z‖ ≤ Real.exp ((C + 6) * d) ∧
    ‖riemannZeta₁ z‖ ≤ Real.exp ((C + 6) * d)
  constructor
  · have hΓw := (norm_Gammaℝ_le_exp hw₀.le hw₂ le_rfl).trans (Real.exp_le_exp.mpr hscale)
    have hc : completedRiemannZeta₀ w =
        riemannZeta w * Gammaℝ w + 1 / w + 1 / (1 - w) := by
      rw [← completed_eq_mul_gamma (Gammaℝ_ne_zero_of_re_pos hw₀), completedRiemannZeta_eq]
      ring
    have h₁ : ‖1 / w‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ hG₀
    have h₂ : ‖1 / (1 - w)‖ ≤ 1 := by
      simpa [norm_sub_rev] using inv_le_one_of_one_le₀ hw₁
    rw [← heq, hc]
    have hb := mul_le_mul hζ hΓw (norm_nonneg _) (by positivity)
    rw [← Real.exp_add] at hb
    calc
      _ ≤ Real.exp (2 * d + C * d) + 1 + 1 := by
        refine (norm_add_le ..).trans (add_le_add ?_ h₂)
        exact (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans hb) h₁)
      _ ≤ Real.exp (2 * d + C * d) * Real.exp (4 * d) := by
        have := Real.one_le_exp (by positivity : 0 ≤ 2 * d + C * d)
        nlinarith [Real.add_one_le_exp (4 * d)]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · have hz₁ : z ≠ 1 := fun h ↦ by simp [h] at hz
    rw [riemannZeta₁_eq_mul hz₁, norm_mul]
    have hsub : ‖z - 1‖ ≤ Real.exp d := (norm_sub_le _ _).trans
      ((by rw [norm_one, add_comm]; exact hd : ‖z‖ + ‖(1 : ℂ)‖ ≤ d).trans (Real.le_exp_self _))
    rcases he with rfl | rfl
    · refine (mul_le_mul hsub hζ (norm_nonneg _) (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have hΓw := (norm_Gamma_le_exp hw₀.le hG₀ le_rfl).trans (Real.exp_le_exp.mpr hscale)
    have hp : ‖(2 * (π : ℂ)) ^ (-w)‖ ≤ 1 := by
      have hπ : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [← ofReal_ofNat, ← ofReal_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hπ),
        neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hπ.le (by linarith)
    have hcos : ‖Complex.cos (π * w / 2)‖ ≤ Real.exp (2 * d) := by
      refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr
        ((abs_im_le_norm _).trans ?_))
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
      nlinarith [Real.pi_lt_four, norm_nonneg w]
    rw [riemannZeta_one_sub (s := w) (by
      intro n h
      rw [h, neg_re, natCast_re] at hw₀
      linarith [Nat.cast_nonneg (α := ℝ) n]) hwne]
    simp only [norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ Real.exp d * (Real.exp d * 1 * Real.exp (C * d) *
          Real.exp (2 * d) * Real.exp (2 * d)) := by gcongr
      _ = _ := by simp only [mul_one, ← Real.exp_add]; ring_nf

private theorem global_bound {f : ℂ → ℂ} (hf : Continuous f)
    (he : f = completedRiemannZeta₀ ∨ f = riemannZeta₁) :
    ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
  obtain ⟨K, hK, h⟩ := growth_outside
  have hg (r : ℝ) (hr : 0 ≤ r) : Real.log 2 ≤ (1 + r) * Real.log (2 + r) := by
    calc
      _ ≤ Real.log (2 + r) := Real.log_le_log zero_lt_two (le_add_of_nonneg_right hr)
      _ ≤ _ := le_mul_of_one_le_left (Real.log_nonneg (by linarith)) (by linarith)
  have hb (z : ℂ) (hz : 3 ≤ ‖z‖) :
      ‖f z‖ ≤ Real.exp (K * ((1 + ‖z‖) * Real.log (2 + ‖z‖))) := by
    rcases he with rfl | rfl
    · exact (h z hz).1
    · exact (h z hz).2
  simpa only [mul_assoc] using hf.exists_log_norm_le_mul_of_le_exp
    (g := fun r ↦ (1 + r) * Real.log (2 + r)) (Real.log_pos one_lt_two) hg hK.le hb

/-- Global logarithmic growth, retaining the logarithm for Jensen's formula. -/
theorem regularized_log_growth :
    ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖riemannZeta₁ z‖) ≤
      C * (1 + ‖z‖) * Real.log (2 + ‖z‖) :=
  global_bound differentiable_riemannZeta₁.continuous (.inr rfl)

theorem regularized_entireOfOrderAtMost_one : Hadamard.EntireOfOrderAtMost 1 riemannZeta₁ :=
  Hadamard.EntireOfOrderAtMost.of_log_mul_log differentiable_riemannZeta₁ regularized_log_growth

end riemannZeta

/-- The same estimate applies to the entire part of the completed zeta function. -/
theorem completedRiemannZeta₀_entireOfOrderAtMost_one :
    Complex.Hadamard.EntireOfOrderAtMost 1 completedRiemannZeta₀ :=
  Complex.Hadamard.EntireOfOrderAtMost.of_log_mul_log differentiable_completedZeta₀
    (riemannZeta.global_bound differentiable_completedZeta₀.continuous (.inl rfl))
