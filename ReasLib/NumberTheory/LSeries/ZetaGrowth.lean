/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.LogDeriv
public import ReasLib.Analysis.SpecialFunctions.Gamma.Vertical
public import ReasLib.NumberTheory.LSeries.ZetaZeros
public import ReasLib.NumberTheory.LSeries.ZetaStripBounds
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two-sided growth estimates for zeta

An Euler product controls both ζ and 1/ζ on the right of one. On a
horizontal ray where the logarithmic derivative is bounded by K, start
the comparison at real part 1 + 1/K and use Grönwall in both directions.
-/

public section

open Complex Set

namespace riemannZeta

/-- An explicit simultaneous estimate throughout the half-plane of
absolute convergence. -/
theorem max_norm_inv_le_of_one_lt_re {σ : ℝ} {s : ℂ} (hσ : 1 < σ) (hs : σ ≤ s.re) :
    max ‖riemannZeta s‖ ‖(riemannZeta s)⁻¹‖ ≤ 1 + (σ - 1)⁻¹ := by
  refine (max_le (norm_riemannZeta_le_of_le_re hσ hs)
    (norm_inv_riemannZeta_le_of_le_re hσ hs)).trans ?_
  have hp := zero_lt_one.trans hσ
  have h := norm_riemannZeta_le (s := σ) hp (by exact_mod_cast hσ.ne')
  rw [← ofReal_one, ← ofReal_sub, norm_inv, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (sub_pos.mpr hσ), ofReal_re] at h
  have hhalf : σ * (1 / 2 * (1 / σ)) = 1 / 2 := by field_simp
  linarith

/-- On a zero-free ray, only the distance to the left of one is charged
in the exponential factor. The derivative bound can depend on the height. -/
theorem max_norm_inv_le_of_logDeriv_le {s : ℂ} (ht : s.im ≠ 0) {K d : ℝ}
    (hK : 0 < K) (hd : 0 ≤ d) (hs : 1 - d ≤ s.re)
    (hb : ∀ z : ℂ, z.im = s.im → s.re ≤ z.re →
      riemannZeta z ≠ 0 ∧ ‖logDeriv riemannZeta z‖ ≤ K) :
    max ‖riemannZeta s‖ ‖(riemannZeta s)⁻¹‖ ≤ (1 + K) * Real.exp (1 + K * d) := by
  let σ := 1 + K⁻¹
  have hσ : 1 < σ := lt_add_of_pos_right _ (by positivity)
  have hright (w : ℂ) (hw : σ ≤ w.re) :
      max ‖riemannZeta w‖ ‖(riemannZeta w)⁻¹‖ ≤ 1 + K := by
    simpa only [σ, add_sub_cancel_left, inv_inv] using max_norm_inv_le_of_one_lt_re hσ hw
  rcases le_total σ s.re with hr | hl
  · exact (hright s hr).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  let w := verticalLine σ s.im
  have hw : w.re = σ := verticalLine_re _ _
  let S := {z : ℂ | s.re ≤ z.re} ∩ {z : ℂ | z.im = s.im}
  have hc : Convex ℝ S :=
    (convex_halfSpace_re_ge _).inter (convex_hyperplane (.mk add_im smul_im) _)
  have hws : w ∈ S := ⟨hl.trans hw.ge, verticalLine_im _ _⟩
  have hss : s ∈ S := ⟨le_refl s.re, rfl⟩
  have hf (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℂ riemannZeta z := by
    apply differentiableAt_riemannZeta
    exact fun he ↦ ht (hz.2.symm.trans (by rw [he, one_im]))
  have hdist : ‖s - w‖ = σ - s.re := by
    rw [norm_sub_rev, show w - s = ((σ - s.re : ℝ) : ℂ) by
      apply Complex.ext <;> simp [w, verticalLine], norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hl)]
  refine (hc.max_norm_inv_le_mul_exp_of_logDeriv_le hf
    (fun z hz ↦ hb z hz.2 hz.1) hws hss).trans ?_
  refine mul_le_mul (hright w hw.ge) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [hdist, show σ - s.re = K⁻¹ + (1 - s.re) by unfold σ; ring,
    mul_add, mul_inv_cancel₀ hK.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hK.le)

open Filter Asymptotics

/-- Uniform reflection of the magnitude of ζ in every bounded vertical
strip, with no exclusion around the zeros on either side. -/
theorem isEquivalent_norm_reflection {S : Set ℝ} {A : ℝ} (hS : ∀ x ∈ S, |x| ≤ A) :
    (fun s ↦ ‖riemannZeta s‖) ~[atImInfty S] fun s : ℂ ↦
      ‖riemannZeta (1 - s)‖ * (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  refine ((IsEquivalent.refl (u := fun s ↦ ‖riemannZeta (1 - s)‖)).mul
    (isEquivalent_norm_Gammaℝ_ratio hS)).congr_left ?_
  filter_upwards [(tendsto_abs_im_atImInfty S).eventually (eventually_gt_atTop 0)] with s hs
  have hg : Gammaℝ (1 - s) ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    apply (abs_pos.mp hs)
    simpa using congrArg im hn
  have h := one_sub_eq_mul_gamma_ratio hg (by
    intro he
    exact (abs_pos.mp hs) (by simpa using congrArg im he))
  rw [sub_sub_cancel] at h
  rw [Pi.mul_apply, ← norm_mul, h]

/-- On the left of the critical line one may discard the factor
$(2π)^{σ-1/2}$ in the upper estimate. -/
theorem exists_lhs_norm_bound (a : ℝ) :
    ∃ C > (0 : ℝ), ∃ T ≥ (1 : ℝ), ∀ s : ℂ, T ≤ |s.im| → s.re ∈ Icc a (1 / 2) →
      ‖riemannZeta s‖ ≤ C * (‖riemannZeta (1 - s)‖ * |s.im| ^ (1 / 2 - s.re)) := by
  have hS (x : ℝ) (hx : x ∈ Icc a (1 / 2)) : |x| ≤ |a| + 1 :=
    abs_le.mpr ⟨by linarith [hx.1, neg_le_abs a], by linarith [hx.2, abs_nonneg a]⟩
  obtain ⟨C, hC, h⟩ := (isEquivalent_norm_reflection hS).isBigO.exists_pos
  obtain ⟨T, hT⟩ := eventually_atImInfty_iff_exists.mp h.bound
  refine ⟨C, hC, max 1 T, le_max_left .., fun s ht hs ↦ ?_⟩
  have h := hT s ((le_max_right ..).trans ht) hs
  rw [norm_norm, Real.norm_of_nonneg (by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
      (sub_nonneg.mpr hs.2)) (norm_nonneg _)) hC.le)
  exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])

end riemannZeta
