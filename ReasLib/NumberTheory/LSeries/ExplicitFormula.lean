/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ExplicitFormula.FunctionalEquation
import ReasLib.NumberTheory.LSeries.ExplicitFormula.Rectangle
import ReasLib.NumberTheory.LSeries.ExplicitFormula.ZeroTerms

/-!
# Explicit formula for ζ

The logarithmic derivative of ξ has an absolutely integrable partial
fraction expansion on both exterior lines after multiplication by the
transform. Subtracting the logarithmic derivative of ζ leaves one pole
at 1. Reflection of the left line supplies the second value at 0.
The argument does not assume the Riemann hypothesis.
-/

noncomputable section

open Complex Filter Topology Set LaplaceTransform Asymptotics

namespace riemannZeta

variable {φ : ℝ → ℂ} {a b : ℝ}

/-- The regular contribution from the completion of ζ, including the
constant subtracted in the genus-one expansion. -/
private def completion (s : ℂ) :=
  completedRiemannZeta₀ 0 - (Real.log Real.pi : ℂ)/2 + digamma (s/2+1)/2

private theorem completion_analytic {s : ℂ} (hs : -2 < s.re) : AnalyticAt ℂ completion s := by
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ z/2+1) s := analyticAt_id.div_const.add analyticAt_const
  have hg := analyticAt_digamma (z := s/2+1) (Gamma_ne_zero_of_re_pos (by simp; linarith))
  exact analyticAt_const.add ((hg.comp (f := fun z : ℂ ↦ z/2+1) hd).div_const)

private theorem completion_growth (ha : a < 2) :
    completion =O[atImInfty (Icc (-a) (1+a))] fun s ↦ (1 + ‖s.im‖) ^ (1/2 : ℝ) := by
  have hc := (isBigO_one_atImInfty (Icc (-a) (1+a)) (r := 1/2) (by norm_num))
  have h₁ : (fun _ ↦ completedRiemannZeta₀ 0 - (Real.log Real.pi : ℂ)/2)
      =O[atImInfty (Icc (-a) (1+a))] fun s ↦ (1 + ‖s.im‖) ^ (1/2 : ℝ) :=
    (isBigO_const_const _ (one_ne_zero : (1 : ℝ) ≠ 0) _).trans hc
  have h₂ := isBigO_digamma_div_two_add_one (a := -a) (b := 1+a) (r := 1/2)
    (by linarith) (by norm_num)
  unfold completion
  simpa only [div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹] using h₁.add (h₂.const_mul_left (2 : ℂ)⁻¹)

private theorem pairing_completion {σ : ℝ} (h : ExplicitTest φ b 2) (hσ : -σ ∈ Ioo (-(1+b)) b)
    (hs : σ ≠ 1) (hz : ∀ s : ℂ, s.re = σ → riemannZeta s ≠ 0) (T : ℝ) :
    pairing (fun s ↦ completion s + 1/(s-1)) φ σ T =
      pairing xiMultiplier φ σ T + pairing (fun s ↦ -logDeriv riemannZeta s) φ σ T := by
  have h₁ (s : ℂ) (he : s.re = σ) : s ≠ 1 := by rintro rfl; exact hs he.symm
  have h₂ : Continuous (fun t : ℝ ↦ xiMultiplier (σ + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    let s := (σ : ℂ) + t * I
    have hn : riemannXi s ≠ 0 := fun e ↦ hz s (by simp [s]) (riemannXi_eq_zero_iff.mp e).2
    have he := differentiable_riemannXi.analyticAt s
    have hu : AnalyticAt ℂ xiMultiplier s :=
      (he.deriv.div he hn).add analyticAt_const
    exact hu.continuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + t * I) (by fun_prop)
  have h₃ : Continuous (fun t : ℝ ↦ -logDeriv riemannZeta (σ + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have he := analyticOn_riemannZeta _ (h₁ (σ + t * I) (by simp))
    exact (he.deriv.div he (hz _ (by simp))).neg.continuousAt.comp
      (f := fun t : ℝ ↦ (σ : ℂ) + t * I) (by fun_prop)
  rw [← h.pairing_add (F := xiMultiplier) (G := fun s ↦ -logDeriv riemannZeta s) hσ h₂ h₃]
  refine congrFun (pairing_congr ?_) T
  intro s he
  rw [xiMultiplier, logDeriv_riemannXi (h₁ s he) (hz _ he), completion]
  ring

/-- The two series converge absolutely and give the same explicit formula
for every test function of order two on a strip of positive width. -/
theorem explicitFormula (h : ExplicitTest φ b 2) (hb : 0 < b) :
    Summable (zeroWeight φ) ∧ Summable (primeWeight φ) ∧
    (∑' ρ, zeroWeight φ ρ) = bilateral φ (-1) + bilateral φ 0 + gammaTerm φ -
      Real.log Real.pi * φ 0 - ∑' n, primeWeight φ n := by
  obtain ⟨a, ha, hab, ha'⟩ : ∃ a, 0 < a ∧ a < b ∧ a < 2 := by
    obtain ⟨a, ha, h'⟩ := exists_between (lt_min hb (by norm_num : (0 : ℝ) < 2))
    exact ⟨a, ha, lt_min_iff.mp h'⟩
  obtain ⟨hz, hz'⟩ := tendsto_xi_pairings h ha hab
  obtain ⟨hp, hp'⟩ := exterior_pairings (h.mono (by decide : 1 ≤ 2)) ha ha' hab
    (integrable_criticalGammaIntegrand h hb)
  refine ⟨hz, hp, ?_⟩
  have hl : -(-a) ∈ Ioo (-(1+b)) b := ⟨by linarith, by linarith⟩
  have hr : -(1+a) ∈ Ioo (-(1+b)) b := ⟨by linarith, by linarith⟩
  have hj := h.tendsto_pairing_sub_of_simple_pole hl hr (p := 1)
    ⟨by simp; linarith, by simp [ha]⟩ 1
    (fun s hs ↦ completion_analytic (s := s) (by linarith [hs.1]))
    (completion_growth ha') (by norm_num) (by norm_num)
  rw [one_mul] at hj
  refine (tendsto_nhds_unique hz' ((hj.add hp').congr fun T ↦ ?_)).trans (by ring)
  rw [pairing_completion h hr (by linarith)
      (fun s hs ↦ riemannZeta_ne_zero_of_one_lt_re (by linarith)),
    pairing_completion h hl (by linarith)
      (fun s hs ↦ ne_zero_of_neg_two_lt_re_of_re_nonpos (by linarith) (by linarith))]
  unfold primeIntegral
  abel

end riemannZeta
