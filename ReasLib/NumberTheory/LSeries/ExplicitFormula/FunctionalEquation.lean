/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ExplicitFormula.GammaTerm
import ReasLib.NumberTheory.LSeries.ZetaZeroSums

/-!
# Reflection of the zeta multiplier

The logarithmic derivative of ξ packages the functional equation. The two
oriented exterior integrals then give a single absolutely convergent prime
sum, the transformed value at zero, the gamma integral and the log π term.
-/

noncomputable section

open Complex Filter Topology Set MeasureTheory LaplaceTransform
open scoped ArithmeticFunction

namespace riemannZeta

variable {φ : ℝ → ℂ} {a b : ℝ}

@[blueprint "kadiri-thm-3-1-q1-functional-eq" (title := "Reflection of the zeta multiplier")]
theorem neg_logDeriv_eq_reflected {s : ℂ} (hs : -2 < s.re) (ht : s.re < 0) :
    -logDeriv riemannZeta s =
      ((-Real.log Real.pi : ℝ) : ℂ) + logDeriv riemannZeta (1-s) + gammaFactor s := by
  have h₁ : s ≠ 1 := fun e ↦ by rw [e] at ht; norm_num at ht
  have h₂ : 1 < (1 - s).re := by simp; linarith
  have h₃ : 1 - s ≠ 1 := fun e ↦ by rw [e] at h₂; norm_num at h₂
  have hn (n : ℕ) : (1-s)/2 ≠ -n := by
    intro he
    have hr := congrArg re he
    rw [div_ofNat_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he := logDeriv_riemannXi_one_sub s
  rw [logDeriv_riemannXi h₃ (riemannZeta_ne_zero_of_one_lt_re h₂),
    logDeriv_riemannXi h₁ (ne_zero_of_neg_two_lt_re_of_re_nonpos hs ht.le),
    digamma_apply_add_one _ hn, sub_right_comm, sub_self, zero_sub] at he
  rw [gammaFactor, regularGammaFactor, ofReal_neg]
  rw [show ((1-s)/2)⁻¹ = -(2/(s-1)) by rw [inv_div, ← neg_div_neg_eq, neg_sub]; ring,
    div_neg] at he
  linear_combination -he

theorem analyticAt_logDeriv_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (logDeriv riemannZeta) s := by
  have h := analyticOn_riemannZeta s (show s ≠ 1 by rintro rfl; norm_num at hs)
  exact h.deriv.div h (riemannZeta_ne_zero_of_one_lt_re hs)

/-- The identity of pairings holds at every finite height. -/
theorem pairing_reflected (h : ExplicitTest φ b) (ha : 0 < a) (ha' : a < 2)
    (hab : a < b) (T : ℝ) :
    pairing (fun s ↦ -logDeriv riemannZeta s) φ (-a) T =
      constantIntegral φ a T + reflectedPrimeIntegral φ a T + gammaIntegral φ a T := by
  have hs : -(-a) ∈ Ioo (-(1+b)) b := ⟨by linarith, by linarith⟩
  have hr : Continuous (fun t : ℝ ↦ logDeriv riemannZeta (1 - ((-a : ℝ) + t * I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (analyticAt_logDeriv_of_one_lt_re (s := 1 - ((-a : ℝ) + t * I))
      (by simp [ha])).continuousAt.comp (f := fun u : ℝ ↦ 1 - ((-a : ℝ) + u * I)) (by fun_prop)
  have hg : Continuous (fun t : ℝ ↦ gammaFactor ((-a : ℝ) + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have he : ((-a : ℝ) + (t : ℂ)*I).re = -a := by simp
    exact (analyticAt_gammaFactor (s := (-a : ℝ) + t * I)
      ⟨by linarith, by linarith⟩ (fun e ↦ by rw [e, zero_re] at he; linarith)).continuousAt.comp
        (f := fun u : ℝ ↦ ((-a : ℝ) : ℂ) + u * I) (by fun_prop)
  rw [pairing_congr (φ := φ) (a := -a)
    (fun s hs ↦ neg_logDeriv_eq_reflected (s := s) (by linarith) (by linarith))]
  rw [h.pairing_add (F := fun s ↦ ((-Real.log Real.pi : ℝ) : ℂ) + logDeriv riemannZeta (1-s))
    (G := gammaFactor) hs (continuous_const.add hr) hg,
    h.pairing_add (F := fun _ ↦ ((-Real.log Real.pi : ℝ) : ℂ))
      (G := fun s ↦ logDeriv riemannZeta (1-s)) hs continuous_const hr]
  rfl

/-- The joint prime contribution with both orientations. -/
def primeWeight (φ : ℝ → ℂ) (n : ℕ) : ℂ :=
  (Λ n : ℂ) * (φ (Real.log n) + φ (-Real.log n) / n)

theorem exterior_pairings (h : ExplicitTest φ b) (ha : 0 < a) (ha' : a < 2) (hab : a < b)
    (hi : Integrable (criticalGammaIntegrand φ)) :
    Summable (primeWeight φ) ∧
    Tendsto (fun T ↦ pairing (fun s ↦ -logDeriv riemannZeta s) φ (-a) T - primeIntegral φ a T)
      atTop (𝓝 (bilateral φ 0 + gammaTerm φ - Real.log Real.pi * φ 0 - ∑' n, primeWeight φ n)) := by
  obtain ⟨hp, hp'⟩ := tendsto_primeIntegral h ha hab
  obtain ⟨hr, hr'⟩ := tendsto_reflectedPrimeIntegral h ha hab
  have he : primeWeight φ = fun n : ℕ ↦ (Λ n : ℂ) * φ (Real.log n)
      + (Λ n : ℂ) / n * φ (-Real.log n) := by
    funext n
    unfold primeWeight
    ring
  simp_rw [pairing_reflected h ha ha' hab, he]
  refine ⟨hp.add hr, ?_⟩
  rw [hp.tsum_add hr]
  convert (((tendsto_constantIntegral h ha hab).add hr').add
    (tendsto_gammaIntegral h ha ha' hab hi)).sub hp' using 2
  push_cast
  ring

end riemannZeta
