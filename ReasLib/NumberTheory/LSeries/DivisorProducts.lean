/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.DivisorFunction
public import ReasLib.NumberTheory.LSeries.ZetaEulerProduct

/-!
# Divisor products and Ramanujan's identity

The pointwise product `σ_α(n) σ_β(n)` is controlled by a translate of the
series of `τ(n)²`. Its Dirichlet series follows from the finite convolution
identity for completely multiplicative functions.
-/

@[expose] public section

open ArithmeticFunction Nat Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma
  ArithmeticFunction.Moebius ArithmeticFunction.omega LSeries.notation

namespace LSeries

theorem eulerFactor_one {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    eulerFactor 1 s p = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [← tsum_geometric_of_norm_lt_one (p.norm_cpow_neg_lt_one s hs)]
  refine tsum_congr fun k ↦ ?_
  rw [term_of_ne_zero (pow_ne_zero k p.prop.ne_zero), Pi.one_apply, one_div, ← Complex.cpow_neg,
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem eulerFactor_divisorSum {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s)
    (hs : 1 < s.re) (p : Nat.Primes) :
    eulerFactor (fun n ↦ ∑ d ∈ n.divisors, f d) s p =
      eulerFactor f s p / (1 - (p : ℂ) ^ (-s)) := by
  rw [← convolution_one, eulerFactor_convolution hf (LSeriesSummable_one_iff.mpr hs),
    eulerFactor_one (zero_lt_one.trans hs), div_eq_mul_inv]

theorem eulerFactor_moebius_sq (s : ℂ) (p : Nat.Primes) :
    eulerFactor (fun n ↦ (μ n : ℂ) ^ 2) s p = 1 + (p : ℂ) ^ (-s) := by
  unfold eulerFactor
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, p.prop.ne_zero, moebius_apply_prime p.prop,
      Complex.cpow_neg, one_div]
  · intro k hk
    have h := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
    simp [term_of_ne_zero (pow_ne_zero k p.prop.ne_zero), moebius_apply_prime_pow p.prop
      (show k ≠ 0 by omega), show k ≠ 1 by omega]

theorem eulerFactor_two_pow_omega {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    eulerFactor (fun n ↦ 2 ^ ω n) s p =
      (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) := by
  rw [← eulerFactor_moebius_sq,
    ← eulerFactor_divisorSum (LSeriesHasSum_moebius_sq hs).LSeriesSummable hs]
  exact eulerFactor_congr (fun {n} hn ↦ by exact_mod_cast (sum_moebius_sq hn).symm) _ _

theorem eulerFactor_tauOnSquares {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    eulerFactor (fun n ↦ τ (n ^ 2)) s p =
      (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) ^ 2 := by
  rw [sq, ← div_div, ← eulerFactor_two_pow_omega hs,
    ← eulerFactor_divisorSum (LSeriesHasSum_two_pow_omega hs).LSeriesSummable hs]
  exact eulerFactor_congr (fun {n} _ ↦ by exact_mod_cast (sum_two_pow_omega n).symm) _ _

end LSeries

namespace ArithmeticFunction

theorem moebius_sq_eulerProduct (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s))
      (LSeries (fun n ↦ (μ n : ℂ) ^ 2) s) := by
  have hm : ((μ : ArithmeticFunction ℂ).ppow 2).IsMultiplicative :=
    isMultiplicative_moebius.intCast.ppow
  refine ((LSeriesHasSum_moebius_sq hs).LSeriesSummable.LSeriesHasSum.eulerProduct ?_).congr_fun
    (fun p ↦ (LSeries.eulerFactor_moebius_sq s p).symm)
  rw [← toArithmeticFunction_eq_self ((μ : ArithmeticFunction ℂ).ppow 2)] at hm
  convert hm using 1
  exact toArithmeticFunction_congr fun _ ↦ by rw [ppow_apply (by decide : 0 < 2), intCoe_apply]

theorem two_pow_omega_eulerProduct (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)))
      (LSeries (fun n ↦ 2 ^ ω n) s) := by
  refine ((LSeriesHasSum_two_pow_omega hs).LSeriesSummable.LSeriesHasSum.eulerProduct ?_).congr_fun
    (fun p ↦ (LSeries.eulerFactor_two_pow_omega hs p).symm)
  exact isAdditive_cardDistinctFactors.pow 2 (fun n hn ↦ by simp [toArithmeticFunction, hn])

end ArithmeticFunction

/-- Termwise domination away from the unused zero coefficient. -/
theorem LSeriesSummable.of_norm_le {f g : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s)
    (h : ∀ n ≠ 0, ‖g n‖ ≤ ‖f n‖) : LSeriesSummable g s := by
  refine Summable.of_norm_bounded hf.norm fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  exact LSeries.norm_term_le s (h n hn)

namespace ArithmeticFunction

theorem isCompletelyMultiplicative_powR (ν : ℂ) :
    ∃ F : ℕ →*₀ ℂ, F.toZeroHom = powR ν := by
  apply (exists_monoidWithZeroHom_iff _).mpr
  refine ⟨isMultiplicative_powR.map_one, fun m n ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [powR_apply (mul_ne_zero hm hn), powR_apply hm, powR_apply hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]

theorem powR_pmul (α β : ℂ) : (powR α).pmul (powR β) = powR (α + β) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [pmul_apply, powR_apply hn, powR_apply hn, powR_apply hn, Complex.cpow_add _ _
    (Nat.cast_ne_zero.mpr hn)]

theorem sigmaR_product (α β : ℂ) :
    ((σᴿ α).pmul (powR β)) * σᴿ α =
      powDivisorConvolution 2 (powR (α + β)) ((σᴿ α).pmul (σᴿ β)) := by
  obtain ⟨f, hf⟩ := isCompletelyMultiplicative_powR α
  obtain ⟨g, hg⟩ := isCompletelyMultiplicative_powR β
  have h := divisorSum_product f g
  dsimp only at h
  rw [hf, hg, powR_pmul, ← sigmaR_eq_zeta_mul_powR, ← sigmaR_eq_zeta_mul_powR] at h
  exact h

theorem norm_sigmaR_le_card_mul_rpow (α : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖σᴿ α n‖ ≤ (τ n : ℝ) * (n : ℝ) ^ max α.re 0 := by
  rw [sigmaR_apply]
  calc
    ‖∑ d ∈ n.divisors, (d : ℂ) ^ α‖ ≤ ∑ d ∈ n.divisors, ‖(d : ℂ) ^ α‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ n.divisors, (n : ℝ) ^ max α.re 0 := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hpos := Nat.pos_of_dvd_of_pos hdvd hn
      rw [Complex.norm_natCast_cpow_of_pos hpos]
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_of_dvd hn hdvd) (le_max_right _ _))
    _ = _ := by rw [ArithmeticFunction.sigma_zero_apply]; simp [nsmul_eq_mul]

theorem LSeriesSummable_sigmaR_product (α β s : ℂ)
    (h1 : 1 < s.re) (h2 : 1 < (s - α).re)
    (h3 : 1 < (s - β).re) (h4 : 1 < (s - α - β).re) :
    LSeriesSummable (fun n ↦ σᴿ α n * σᴿ β n) s := by
  let t := max α.re 0 + max β.re 0
  have ht : 1 < (s - (t : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re] at h2 h3 h4 ⊢
    rcases le_total α.re 0 with ha | ha <;> rcases le_total β.re 0 with hb | hb
    · simpa [t, max_eq_right ha, max_eq_right hb] using h1
    · simpa [t, max_eq_right ha, max_eq_left hb] using h3
    · simpa [t, max_eq_left ha, max_eq_right hb] using h2
    · simp only [t, max_eq_left ha, max_eq_left hb]
      linarith
  have h : LSeriesSummable (fun n ↦ (τ n : ℂ) ^ 2 * (n : ℂ) ^ (t : ℂ)) s := by
    rw [LSeriesSummable, LSeries.term_mul_cpow (fun n ↦ (τ n : ℂ) ^ 2)]
    exact (LSeriesHasSum_tau_sq ht).LSeriesSummable
  refine h.of_norm_le fun n hn ↦ ?_
  have hp := Nat.pos_of_ne_zero hn
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast_cpow_of_pos hp, Complex.ofReal_re]
  refine (mul_le_mul (norm_sigmaR_le_card_mul_rpow α hp) (norm_sigmaR_le_card_mul_rpow β hp)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← sq, ← Real.rpow_add (Nat.cast_pos.mpr hp)]

/-- Ramanujan's Dirichlet series identity with absolute convergence on the
intersection of the four zeta half-planes. -/
theorem LSeriesHasSum_sigmaR_product (α β s : ℂ)
    (h₁ : 1 < s.re) (h₂ : 1 < (s - α).re)
    (h₃ : 1 < (s - β).re) (h₄ : 1 < (s - α - β).re) :
    LSeriesHasSum (fun n ↦ σᴿ α n * σᴿ β n) s
      (riemannZeta s * riemannZeta (s - α) * riemannZeta (s - β) *
        riemannZeta (s - α - β) / riemannZeta (2 * s - α - β)) := by
  have hs : 1 < (2 * s - α - β).re := by
    simp only [two_mul, Complex.sub_re, Complex.add_re] at h₄ ⊢
    linarith
  have hb : LSeriesHasSum ((σᴿ α).pmul (powR β)) s
      (riemannZeta (s - β) * riemannZeta (s - α - β)) := by
    rw [sub_right_comm s α β]
    have h := LSeriesHasSum_sigmaR α h₃ (by rwa [sub_right_comm])
    rw [LSeriesHasSum, ← LSeries.term_mul_cpow] at h
    refine (LSeriesHasSum_congr _ _ (fun {n} hn ↦ ?_)).mp h
    rw [pmul_apply, powR_apply hn]
  have hp := LSeriesHasSum_mul hb (LSeriesHasSum_sigmaR α h₁ h₂)
  rw [sigmaR_product] at hp
  have hd : LSeriesHasSum (powR (α + β)) (↑(2 : ℕ) * s) (riemannZeta (2 * s - α - β)) := by
    rw [Nat.cast_ofNat, ← sub_add_eq_sub_sub]
    exact LSeriesHasSum_powR _ (by rwa [sub_add_eq_sub_sub])
  have ht : LSeriesSummable ((σᴿ α).pmul (σᴿ β)) s :=
    LSeriesSummable_sigmaR_product α β s h₁ h₂ h₃ h₄
  have hr := LSeriesHasSum.powDivisorConvolution (RingHom.id ℂ)
    (f := powR (α + β)) (g := (σᴿ α).pmul (σᴿ β)) (k := 2) (by decide) hd ht.LSeriesHasSum
  refine LSeriesHasSum_iff.mpr ⟨ht, (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).mpr ?_⟩
  have he := hr.unique hp
  rw [mul_comm] at he
  exact he.trans (by ring)

end ArithmeticFunction
