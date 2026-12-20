/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.LaplaceTransform.Contour
import ReasLib.Analysis.SpecialFunctions.Gamma.Digamma
import ReasLib.NumberTheory.LSeries.ExplicitFormula.PrimeTerms

/-!
# The Gamma term of the explicit formula

The recurrence moves the first digamma away from zero. The regular part
is analytic for −2 < Re s < 1. Its single missing fraction contributes
the transform at zero when shifting the contour to the critical line.
-/

noncomputable section

open Complex ComplexConjugate Asymptotics Set Filter MeasureTheory Topology LaplaceTransform

namespace riemannZeta

variable {φ : ℝ → ℂ} {a b r : ℝ} {s : ℂ}

def regularGammaFactor (s : ℂ) := (digamma (s/2+1) + digamma ((1-s)/2)) / 2

def gammaFactor (s : ℂ) := regularGammaFactor s - 1/s

theorem gammaFactor_eq (hs : -2 < s.re) (h0 : s ≠ 0) :
    gammaFactor s = (digamma (s/2) + digamma ((1-s)/2)) / 2 := by
  have hn (n : ℕ) : s/2 ≠ -n := by
    intro he
    cases n with
    | zero => simp [h0] at he
    | succ n =>
      have hr := congrArg re he
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [gammaFactor, regularGammaFactor, digamma_apply_add_one _ hn]
  field_simp
  ring

@[blueprint "kadiri-thm-3-1-q1-gamma-symmetrization" (title := "Gamma term on the critical line")]
theorem gammaFactor_critical (hs : s.re = 1 / 2) :
    gammaFactor s = ((digamma (s/2)).re : ℂ) := by
  have hconj : 1 - s = conj s := by apply Complex.ext <;> simp [hs]; ring
  rw [gammaFactor_eq (by linarith) (by rintro rfl; norm_num at hs), hconj,
    show conj s / 2 = conj (s/2) by rw [map_div₀, map_ofNat], digamma_conj, Complex.add_conj]
  push_cast
  ring

theorem analyticAt_regularGammaFactor (hs : s.re ∈ Ioo (-2) 1) :
    AnalyticAt ℂ regularGammaFactor s := by
  have h₁ : 0 < (s/2+1).re := by simp; linarith [hs.1]
  have h₂ : 0 < ((1-s)/2).re := by simp; linarith [hs.2]
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ z/2+1) s := analyticAt_id.div_const.add analyticAt_const
  have he : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)/2) s := (analyticAt_const.sub analyticAt_id).div_const
  exact (((analyticAt_digamma (Gamma_ne_zero_of_re_pos h₁)).comp (f := fun z : ℂ ↦ z/2+1) hd).add
    ((analyticAt_digamma (Gamma_ne_zero_of_re_pos h₂)).comp (f := fun z : ℂ ↦ (1-z)/2) he)).div_const

theorem analyticAt_gammaFactor (hs : s.re ∈ Ioo (-2) 1) (h0 : s ≠ 0) :
    AnalyticAt ℂ gammaFactor s :=
  (analyticAt_regularGammaFactor hs).sub (analyticAt_const.div analyticAt_id h0)

theorem isBigO_regularGammaFactor (ha : -2 < a) (hb : b < 1) (hr : 0 < r) :
    regularGammaFactor =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖)^r := by
  have h₂ : (fun s : ℂ ↦ digamma ((1-s)/2)) =O[atImInfty (Icc a b)]
      fun s ↦ (1 + ‖s.im‖)^r := by
    refine isBigO_digamma_comp (a := (1-b)/2) (b := (1-a)/2) (t := im) (by linarith) hr ?_
    filter_upwards [eventually_re_mem (Icc a b)] with s hs
    simp only [div_ofNat_re, sub_re, one_re, div_ofNat_im, sub_im, one_im, zero_sub, mem_Icc,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by linarith [abs_nonneg s.im]⟩
  unfold regularGammaFactor
  simpa only [div_eq_mul_inv, mul_comm (2 : ℂ)⁻¹] using
    ((isBigO_digamma_div_two_add_one ha hr).add h₂).const_mul_left (2 : ℂ)⁻¹

theorem isBigO_gammaFactor (ha : -2 < a) (hb : b < 1) (hr : 0 < r) :
    gammaFactor =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖)^r := by
  unfold gammaFactor
  simpa only [sub_zero] using (isBigO_regularGammaFactor ha hb hr).sub
    ((isBigO_div_sub_atImInfty 1 0 _).trans (isBigO_one_atImInfty _ hr.le))
/-- Kadiri's `I_3(T)`: the gamma-factor piece of the truncated `σ = -a` contour integral. -/
@[blueprint
  "kadiri-thm-3-1-q1-I-3"
  (title := "Kadiri's $I_3(T)$: the gamma-factor piece")
  (statement := /-- Kadiri's $I_3(T)$ from \cite[p.~12]{Kadiri2005}: the gamma-factor
  piece of the functional-equation rewrite of the $\sigma = -a$ integral,
  $$ I_3(T) \;:=\; \frac{1}{2\pi i} \int_{-a - iT}^{-a + iT}
                  \frac{1}{2}\Big\{
                    \frac{\Gamma'}{\Gamma}\!\Big(\frac{s}{2}\Big)
                  + \frac{\Gamma'}{\Gamma}\!\Big(\frac{1-s}{2}\Big)
                  \Big\}\, \Phi(-s)\, ds. $$
  Its $T \to \infty$ limit is given by \ref{kadiri-thm-3-1-q1-eq-15}: shifting the
  contour to the critical line $\Re s = 1/2$ picks up a $+\Phi(0)$ residue at $s = 0$
  (from the pole of $\Gamma'/\Gamma(s/2)$ at the origin), and the
  $\Gamma'/\Gamma$-symmetrization (\ref{kadiri-thm-3-1-q1-gamma-symmetrization}) on
  $\Re s = 1/2$ collapses the two gamma terms into $\Re[\Gamma'/\Gamma(s/2)]$. -/)
  (latexEnv := "definition")]
def gammaIntegral (φ : ℝ → ℂ) (a : ℝ) := pairing gammaFactor φ (-a)

def criticalGammaIntegrand (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((digamma ((1/2 + (t : ℂ) * I)/2)).re : ℂ) * bilateral φ (-(1/2 + t * I))

def gammaTerm (φ : ℝ → ℂ) := (1 / (2 * Real.pi) : ℂ) * ∫ t, criticalGammaIntegrand φ t

private theorem criticalGammaIntegrand_eq (φ : ℝ → ℂ) :
    criticalGammaIntegrand φ =
      fun t : ℝ ↦ gammaFactor ((1/2 : ℝ) + t * I) * bilateral φ (-((1/2 : ℝ) + t * I)) := by
  ext t
  rw [gammaFactor_critical (by simp)]
  simp [criticalGammaIntegrand]

theorem integrable_criticalGammaIntegrand (h : ExplicitTest φ b 2) (hb : 0 < b) :
    Integrable (criticalGammaIntegrand φ) := by
  rw [criticalGammaIntegrand_eq]
  have hσ : -(1/2 : ℝ) ∈ Ioo (-(1+b)) b := ⟨by linarith, by linarith⟩
  have hg := h.isBigO_mul_bilateral hσ hσ (isBigO_gammaFactor (r := 1/2)
    (by norm_num) (by norm_num) (by norm_num))
  refine hg.integrable_vertical_of_rpow ⟨le_refl _, le_refl _⟩ ?_ (by norm_num)
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have he : ((1/2 : ℝ) + (t : ℂ)*I).re = 1/2 := by simp
  have ha := analyticAt_gammaFactor (s := (1/2 : ℝ) + t * I)
    ⟨by rw [he]; norm_num, by rw [he]; norm_num⟩ (fun e ↦ by rw [e] at he; norm_num at he)
  exact (ha.mul (h.analyticAt_neg (by rwa [he]))).continuousAt.comp
    (f := fun u : ℝ ↦ ((1/2 : ℝ) : ℂ) + u * I) (by fun_prop)

@[blueprint "kadiri-thm-3-1-q1-eq-15" (title := "Gamma term of the explicit formula")]
theorem tendsto_gammaIntegral (h : ExplicitTest φ b) (ha : 0 < a) (ha' : a < 2) (hab : a < b)
    (hi : Integrable (criticalGammaIntegrand φ)) :
    Tendsto (gammaIntegral φ a) atTop (𝓝 (bilateral φ 0 + gammaTerm φ)) := by
  have hs : -(-a) ∈ Ioo (-(1+b)) b := ⟨by linarith, by linarith⟩
  have ht : -(1/2 : ℝ) ∈ Ioo (-(1+b)) b := ⟨by linarith, by linarith⟩
  have hj := h.tendsto_pairing_sub_of_simple_pole hs ht (p := 0)
    ⟨by simp; linarith, by simp⟩ (-1) (fun z hz ↦ analyticAt_regularGammaFactor
      ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (isBigO_regularGammaFactor (r := 1/2) (by linarith) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  rw [show (fun s ↦ regularGammaFactor s + -1 / (s - 0)) = gammaFactor by
    ext; simp [gammaFactor, sub_eq_add_neg, div_eq_mul_inv], neg_zero, neg_one_mul] at hj
  have hr : Tendsto (pairing gammaFactor φ (1/2)) atTop (𝓝 (gammaTerm φ)) := by
    rw [criticalGammaIntegrand_eq] at hi
    simpa only [VerticalIntegral'_eq_integral, gammaTerm, criticalGammaIntegrand_eq] using
      (LaplaceTransform.tendsto_pairing (F := gammaFactor) (φ := φ) (a := 1/2) hi)
  simpa only [sub_sub_cancel, sub_neg_eq_add, add_comm, gammaIntegral] using hr.sub hj

end riemannZeta
