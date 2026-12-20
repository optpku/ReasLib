/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Architect
import ReasLib.Analysis.LaplaceTransform.Series
import ReasLib.Analysis.LaplaceTransform.Strip
import ReasLib.NumberTheory.LSeries.ZetaLogDirichletSeries

/-!
# Prime terms of the explicit formula

The two lines carry the same absolutely convergent series in different
coordinates. The direct line evaluates the test function at log n, the
reflected line at -log n with an extra factor 1/n. The centre term uses
the same pairing with a constant multiplier.
-/

noncomputable section

open Asymptotics Complex Filter Topology Set LaplaceTransform
open scoped ArithmeticFunction

namespace riemannZeta

/-- Test functions on the strip symmetric under s ↦ 1 - s. The signs are
reversed because the transform in the contour integral is evaluated at -s. -/
abbrev ExplicitTest (φ : ℝ → ℂ) (b : ℝ) (k : ℕ := 1) : Prop :=
  SmoothStrip φ (-(1+b)) b k

variable {φ : ℝ → ℂ} {b a : ℝ}

private theorem strip_of_decay
    (h : (fun y : ℝ ↦ φ y * exp ((y : ℂ) / 2))
      =O[cocompact ℝ] fun y ↦ Real.exp (-(1/2 + b) * |y|)) :
    HasStrip φ (-(1 + b)) b := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  have he (y : ℝ) (hy : ‖φ y * exp ((y : ℂ) / 2)‖ ≤
      C * ‖Real.exp (-(1/2 + b) * |y|)‖) :
      ‖φ y‖ ≤ C * Real.exp (-(1/2 + b) * |y| - y/2) := by
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    simpa [norm_mul, Complex.norm_exp, abs_of_pos (Real.exp_pos _)] using hy
  constructor
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC.filter_mono atTop_le_cocompact, eventually_ge_atTop 0] with y hy hy'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, show -(1 + b) * y =
      -(1/2 + b) * |y| - y/2 by rw [abs_of_nonneg hy']; ring]
    exact he y hy
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC.filter_mono atBot_le_cocompact, eventually_le_atBot 0] with y hy hy'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, show b * y =
      -(1/2 + b) * |y| - y/2 by rw [abs_of_nonpos hy']; ring]
    exact he y hy

/-- The usual centred decay hypotheses of Kadiri's explicit formula. -/
theorem ExplicitTest.of_decay (hφ : ContDiff ℝ 1 φ)
    (h : (fun y : ℝ ↦ φ y * exp ((y : ℂ) / 2))
      =O[cocompact ℝ] fun y ↦ Real.exp (-(1/2 + b) * |y|))
    (hd : (fun y : ℝ ↦ deriv φ y * exp ((y : ℂ) / 2))
      =O[cocompact ℝ] fun y ↦ Real.exp (-(1/2 + b) * |y|)) : ExplicitTest φ b :=
  SmoothStrip.of_one hφ (strip_of_decay h) (strip_of_decay hd)

theorem ExplicitTest.of_decay_iterated {k : ℕ} (hc : ContDiff ℝ k φ)
    (h : ∀ j ≤ k, (fun y : ℝ ↦ iteratedDeriv j φ y * exp ((y : ℂ) / 2))
      =O[cocompact ℝ] fun y ↦ Real.exp (-(1/2 + b) * |y|)) : ExplicitTest φ b k :=
  ⟨hc, fun j hj ↦ strip_of_decay (h j hj)⟩

private theorem ExplicitTest.tendsto_pairing {ι : Type*} [Countable ι] {F : ℂ → ℂ}
    {σ : ℝ} {c : ι → ℂ} {x : ι → ℝ} (h : ExplicitTest φ b) (hs : -σ ∈ Ioo (-(1 + b)) b)
    (hx : ∀ i, c i ≠ 0 → 0 < x i)
    (hF : ∀ s : ℂ, s.re = σ → HasSum (fun i ↦ c i * (x i : ℂ) ^ (-s)) (F s)) :
    Summable (fun i ↦ c i * φ (Real.log (x i))) ∧
    Tendsto (pairing F φ σ) atTop (𝓝 (∑' i, c i * φ (Real.log (x i)))) := by
  obtain ⟨B, _, hb⟩ := h.strip.bound h.smooth.continuous hs
  obtain ⟨D, hd⟩ := h.strip.deriv_bound h.deriv.strip h.smooth hs
  exact pairing_series hx hF (h.strip.integrable_weight h.smooth.continuous hs)
    (h.smooth.differentiable one_ne_zero) hb hd

@[blueprint
  "kadiri-thm-3-1-q1-I"
  (title := "Truncated contour integral $I(T)$ on $\\sigma = 1 + a$")
  (statement := /-- Kadiri's $I(T)$ from \cite[p.~12]{Kadiri2005}: the truncated contour
  integral
  $$ I(T) \;:=\; \frac{1}{2\pi i} \int_{1+a-iT}^{1+a+iT}
              \!\!\!\! \left(-\frac{\zeta'}{\zeta}\right)\!(s)\, \Phi(-s)\, ds, $$
  where $\Phi(s) := \int_{-\infty}^\infty \varphi(y) e^{-sy}\, dy$ is the bilateral Laplace transform of
  $\varphi$. The $T \to \infty$ limit of $I(T)$ is the Mellin-contour identity of
  \ref{kadiri-thm-3-1-q1-eq-11}, and its rectangle decomposition is equation~(12) of
  \cite{Kadiri2005} (\ref{kadiri-thm-3-1-q1-eq-12}). -/)
  (latexEnv := "definition")]
def primeIntegral (φ : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  pairing (fun s ↦ -logDeriv riemannZeta s) φ (1 + a)

@[blueprint
  "kadiri-thm-3-1-q1-I-1"
  (title := "Kadiri's $I_1(T)$: the constant $\\log(1/\\pi)$ piece")
  (statement := /-- Kadiri's $I_1(T)$ from \cite[p.~12]{Kadiri2005}: the constant-prefactor
  piece of the functional-equation rewrite of the $\sigma = -a$ integral,
  $$ I_1(T) \;:=\; \frac{1}{2\pi i} \int_{-a - iT}^{-a + iT}
                  \log\!\Big(\frac{1}{\pi}\Big)\, \Phi(-s)\, ds. $$
  Its $T \to \infty$ limit is given by \ref{kadiri-thm-3-1-q1-eq-13}. -/)
  (latexEnv := "definition")]
def constantIntegral (φ : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  pairing (fun _ ↦ ((-Real.log Real.pi : ℝ) : ℂ)) φ (-a)

@[blueprint
  "kadiri-thm-3-1-q1-I-2"
  (title := "Kadiri's $I_2(T)$: the reflected Dirichlet-series piece")
  (statement := /-- Kadiri's $I_2(T)$ from \cite[p.~12]{Kadiri2005}: the reflected
  Dirichlet-series piece of the functional-equation rewrite of the $\sigma = -a$
  integral,
  $$ I_2(T) \;:=\; \frac{1}{2\pi i} \int_{-a - iT}^{-a + iT}
                  \frac{\zeta'}{\zeta}(1-s)\, \Phi(-s)\, ds. $$

  \emph{Sign:} the $+\zeta'/\zeta(1-s)$ integrand comes from substituting the
  (corrected) functional equation
  $-\zeta'/\zeta(s) = -\log\pi + \zeta'/\zeta(1-s) + \tfrac{1}{2}\{\Gamma'/\Gamma(s/2)
  + \Gamma'/\Gamma((1-s)/2)\}$ (see \ref{kadiri-thm-3-1-q1-functional-eq}) into the
  integrand of the $\sigma = -a$ integral and reading off the middle term. The paper
  states the integrand with a leading minus, which is a typo (matching the sign typo
  in the functional equation on \cite[p.~12]{Kadiri2005}). Its $T \to \infty$ limit
  is given by \ref{kadiri-thm-3-1-q1-eq-14}. -/)
  (latexEnv := "definition")]
def reflectedPrimeIntegral (φ : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  pairing (fun s ↦ logDeriv riemannZeta (1 - s)) φ (-a)

@[blueprint "kadiri-thm-3-1-q1-eq-11" (title := "Direct prime sum")]
theorem tendsto_primeIntegral (h : ExplicitTest φ b) (ha : 0 < a) (hab : a < b) :
    Summable (fun n : ℕ ↦ (Λ n : ℂ) * φ (Real.log n)) ∧
    Tendsto (primeIntegral φ a) atTop
      (𝓝 (∑' n : ℕ, (Λ n : ℂ) * φ (Real.log n))) := by
  refine h.tendsto_pairing (x := fun n : ℕ ↦ (n : ℝ)) (c := fun n ↦ (Λ n : ℂ))
    ⟨by linarith, by linarith⟩ ?_ ?_
  · intro n hn
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun he ↦ hn (by simp [he]))
  · intro s hs
    have hsum := ArithmeticFunction.hasSum_vonMangoldt_div_cpow (show 1 < s.re by linarith)
    simpa only [ofReal_natCast, cpow_neg, ← div_eq_mul_inv, logDeriv_apply, neg_div] using hsum

@[blueprint "kadiri-thm-3-1-q1-eq-13" (title := "Constant term at the origin")]
theorem tendsto_constantIntegral (h : ExplicitTest φ b) (ha : 0 < a) (hab : a < b) :
    Tendsto (constantIntegral φ a) atTop (𝓝 (φ 0 * ((-Real.log Real.pi : ℝ) : ℂ))) := by
  rw [mul_comm]
  exact tendsto_pairing_const _
    (h.strip.integrable_weight h.smooth.continuous ⟨by linarith, by linarith⟩)
    h.smooth.continuous (h.smooth.differentiable one_ne_zero _)

@[blueprint "kadiri-thm-3-1-q1-eq-14" (title := "Reflected prime sum")]
theorem tendsto_reflectedPrimeIntegral (h : ExplicitTest φ b) (ha : 0 < a) (hab : a < b) :
    Summable (fun n : ℕ ↦ ((Λ n : ℂ) / (n : ℂ)) * φ (-Real.log n)) ∧
    Tendsto (reflectedPrimeIntegral φ a) atTop
      (𝓝 (-∑' n : ℕ, ((Λ n : ℂ) / (n : ℂ)) * φ (-Real.log n))) := by
  rw [← summable_neg_iff]
  simp_rw [← tsum_neg, ← neg_mul, ← Real.log_inv]
  refine h.tendsto_pairing (x := fun n : ℕ ↦ (n : ℝ)⁻¹) (c := fun n ↦ -((Λ n : ℂ) / n))
    ⟨by linarith, by linarith⟩ ?_ ?_
  · intro n hn
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun he ↦ hn (by simp [he])))
  · intro s hs
    have hsum := (ArithmeticFunction.hasSum_vonMangoldt_div_cpow
      (show 1 < (1 - s).re by simp [hs, ha])).neg
    rw [neg_div, neg_neg, ← logDeriv_apply] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [← ofReal_natCast, arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_ne_zero.symm
    rw [ofReal_inv, ofReal_natCast, inv_cpow _ _ harg, sub_eq_add_neg, cpow_add _ _ hn', cpow_one]
    simp only [div_eq_mul_inv, mul_inv, neg_mul, mul_assoc]

end riemannZeta
