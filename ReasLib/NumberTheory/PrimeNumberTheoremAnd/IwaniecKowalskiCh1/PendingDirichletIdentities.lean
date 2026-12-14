import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IwaniecKowalskiCh1

open scoped ArithmeticFunction
open EulerProduct Finset Nat

namespace ArithmeticFunction

private lemma sq_succ_le_choose_add_three (k : ℕ) : (k + 1) ^ 2 ≤ (k + 3).choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 * k + 3 ≤ (k + 3).choose 2 := by
      rw [Nat.choose_two_right, show k + 3 - 1 = k + 2 by omega,
        Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      nlinarith
    change (k + 2) ^ 2 ≤ (k + 4).choose 3
    rw [show (k + 4).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 from
      Nat.choose_succ_succ (k + 3) 2]
    nlinarith

private lemma sqTau_le_d_four (n : ℕ) : sqTau n ≤ d 4 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [isMultiplicative_sqTau.multiplicative_factorization _ hn,
      prod_factorization_eq_prod_primeFactors,
      (d_isMultiplicative 4).multiplicative_factorization _ hn,
      prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  let k := n.factorization p
  change (τ (p ^ k)) ^ 2 ≤ d 4 (p ^ k)
  rw [tau_prime_pow hp', d_apply_prime_pow (by decide : 0 < 4) hp']
  simpa only [show ∀ a : ℕ, a + 4 - 1 = a + 3 by omega] using sq_succ_le_choose_add_three k

private lemma norm_sigmaR_le_card_mul_rpow (α : ℂ) {n : ℕ} (hn : 0 < n) :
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

/-- The coefficient series in Ramanujan's Dirichlet - series identity converges absolutely. -/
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
  rw [LSeriesSummable, ← summable_norm_iff]
  refine ((LSeries_d_summable 4 ht).norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  have hp := Nat.pos_of_ne_zero hn
  have hr : (0 : ℝ) < n := by exact_mod_cast hp
  have hcoeff : ‖σᴿ α n‖ * ‖σᴿ β n‖ ≤ (d 4 n : ℝ) * (n : ℝ) ^ t := by
    calc
      _ ≤ ((τ n : ℝ) * (n : ℝ) ^ max α.re 0) *
          ((τ n : ℝ) * (n : ℝ) ^ max β.re 0) :=
        mul_le_mul (norm_sigmaR_le_card_mul_rpow α hp) (norm_sigmaR_le_card_mul_rpow β hp)
          (norm_nonneg _) (by positivity)
      _ = (τ n : ℝ) ^ 2 * (n : ℝ) ^ t := by rw [show (n : ℝ) ^ t =
        (n : ℝ) ^ max α.re 0 * (n : ℝ) ^ max β.re 0 from Real.rpow_add hr _ _]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sqTau_le_d_four n) (by positivity)
  simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul,
    Complex.norm_natCast_cpow_of_pos hp, Complex.sub_re, Complex.ofReal_re]
  rw [Real.rpow_sub hr, div_div_eq_mul_div]
  have hnorm : ‖(d 4 : ArithmeticFunction ℂ) n‖ = (d 4 n : ℝ) := Complex.norm_natCast _
  rw [hnorm]
  exact div_le_div_of_nonneg_right hcoeff (by positivity)

private def geometricPrefix (a : ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), a ^ i

private lemma geometricPrefix_succ (a : ℂ) (n : ℕ) :
    geometricPrefix a (n + 1) = geometricPrefix a n + a ^ (n + 1) :=
  sum_range_succ (fun i ↦ a ^ i) (n + 1)

private lemma hasSum_pow_mul_geometricPrefix (x y : ℂ) (hx : ‖x‖ < 1) (hxy : ‖x * y‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ n * geometricPrefix y n) ((1 - x * y)⁻¹ * (1 - x)⁻¹) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_geometric_of_norm_lt_one hxy) (summable_norm_geometric_of_norm_lt_one hx)
  rw [tsum_geometric_of_norm_lt_one hxy, tsum_geometric_of_norm_lt_one hx] at h
  have hcoeff : (fun n : ℕ ↦ ∑ k ∈ range (n + 1), (x * y) ^ k * x ^ (n - k)) =
      (fun n : ℕ ↦ x ^ n * geometricPrefix y n) := by
    funext n
    rw [geometricPrefix, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    calc
      (x * y) ^ k * x ^ (n - k) = (x ^ k * x ^ (n - k)) * y ^ k := by rw [mul_pow]; ring
      _ = x ^ n * y ^ k := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rwa [hcoeff] at h

private lemma hasSum_shift_one {f : ℕ → ℂ} {s : ℂ} (h : HasSum f s) :
    HasSum (fun n : ℕ ↦ f (n + 1)) (s - f 0) := by
  have hs : Summable (fun n : ℕ ↦ f (n + 1)) :=
    h.summable.comp_injective (fun _ _ e ↦ Nat.add_right_cancel e)
  have ht := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at ht
  have he : (∑' n : ℕ, f (n + 1)) = s - f 0 := by linear_combination -ht
  rw [← he]
  exact hs.hasSum

private lemma one_sub_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hx
  exact lt_irrefl _ hx

private lemma ramanujan_local_geometric (a b z : ℂ)
    (hz : ‖z‖ < 1) (ha : ‖a * z‖ < 1) (hb : ‖b * z‖ < 1) (hab : ‖a * b * z‖ < 1)
    (hs : Summable (fun n : ℕ ↦ geometricPrefix a n * geometricPrefix b n * z ^ n)) :
    (∑' n : ℕ, geometricPrefix a n * geometricPrefix b n * z ^ n) =
      (1 - a * b * z ^ 2) / ((1 - z) * (1 - a * z) * (1 - b * z) * (1 - a * b * z)) := by
  let f (n : ℕ) := geometricPrefix a n * geometricPrefix b n * z ^ n
  let u (n : ℕ) := (a * z) ^ n * geometricPrefix b n
  let v (n : ℕ) := (b * z) ^ n * geometricPrefix a n
  have hu : HasSum u ((1 - a * b * z)⁻¹ * (1 - a * z)⁻¹) := by
    have e : a * z * b = a * b * z := by ring
    simpa [u, e] using hasSum_pow_mul_geometricPrefix (a * z) b ha (e.symm ▸ hab)
  have hv : HasSum v ((1 - a * b * z)⁻¹ * (1 - b * z)⁻¹) := by
    have e : b * z * a = a * b * z := by ring
    simpa [v, e] using hasSum_pow_mul_geometricPrefix (b * z) a hb (e.symm ▸ hab)
  have hsa : HasSum f (∑' n, f n) := hs.hasSum
  have hrel (n : ℕ) : f (n + 1) - z * f n = u (n + 1) + (b * z) * v n := by
    dsimp [f, u, v]
    rw [geometricPrefix_succ a, geometricPrefix_succ b]
    simp only [mul_pow, pow_succ]
    ring
  have hl := (hasSum_shift_one hsa).sub (hsa.mul_left z)
  change HasSum (fun n : ℕ ↦ f (n + 1) - z * f n) _ at hl
  rw [funext hrel] at hl
  have h := hl.unique ((hasSum_shift_one hu).add (hv.mul_left (b * z)))

  have hf0 : f 0 = 1 := by simp [f, geometricPrefix]
  have hu0 : u 0 = 1 := by simp [u, geometricPrefix]
  rw [hf0, hu0] at h
  change (∑' n, f n) = _
  rw [(eq_div_iff (one_sub_ne_zero_of_norm_lt_one hz)).2
    (show (∑' n, f n) * (1 - z) =
        (1 - a * b * z)⁻¹ * (1 - a * z)⁻¹ + b * z * ((1 - a * b * z)⁻¹ * (1 - b * z)⁻¹) by
      linear_combination h)]
  field_simp [one_sub_ne_zero_of_norm_lt_one hz, one_sub_ne_zero_of_norm_lt_one ha,
    one_sub_ne_zero_of_norm_lt_one hb, one_sub_ne_zero_of_norm_lt_one hab]
  ring

private lemma norm_prime_cpow_neg_lt_one (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)

private lemma ramanujan_prime_eulerFactor (α β s : ℂ) (p : Nat.Primes)
    (h1 : 1 < s.re) (h2 : 1 < (s - α).re) (h3 : 1 < (s - β).re)
    (h4 : 1 < (s - α - β).re) :
    (1 - (p : ℂ) ^ (-(2 * s - α - β)))⁻¹ *
      sumOnPrimePows (LSeries.term (fun n ↦ σᴿ α n * σᴿ β n) s) p =
      (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - (p : ℂ) ^ (-(s - α)))⁻¹ *
        (1 - (p : ℂ) ^ (-(s - β)))⁻¹ * (1 - (p : ℂ) ^ (-(s - α - β)))⁻¹ := by
  let a : ℂ := (p : ℂ) ^ α
  let b : ℂ := (p : ℂ) ^ β
  let z : ℂ := (p : ℂ) ^ (-s)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have e1 : a * z = (p : ℂ) ^ (-(s - α)) := by
    dsimp only [a, z]
    rw [← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have e2 : b * z = (p : ℂ) ^ (-(s - β)) := by
    dsimp only [b, z]
    rw [← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have e3 : a * b * z = (p : ℂ) ^ (-(s - α - β)) := by
    dsimp only [a, b, z]
    rw [← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have e4 : a * b * z ^ 2 = (p : ℂ) ^ (-(2 * s - α - β)) := by
    dsimp only [a, b, z]
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hp0, ← Complex.cpow_add _ _ hp0]
    congr 1
    push_cast
    ring
  have hterm (n : ℕ) : LSeries.term (fun n ↦ σᴿ α n * σᴿ β n) s (p.val ^ n) =
      geometricPrefix a n * geometricPrefix b n * z ^ n := by
    rw [LSeries.term_of_ne_zero (pow_ne_zero n p.prop.ne_zero),
      sigmaR_apply_prime_pow p.prop, sigmaR_apply_prime_pow p.prop,
      div_eq_mul_inv, ← Complex.cpow_neg]
    simp only [geometricPrefix, a, b, z, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul]
  have hs : Summable (fun n : ℕ ↦ geometricPrefix a n * geometricPrefix b n * z ^ n) :=
    ((LSeriesSummable_sigmaR_product α β s h1 h2 h3 h4).comp_injective
      (Nat.pow_right_injective p.prop.one_lt)).congr hterm
  have hz : ‖z‖ < 1 := norm_prime_cpow_neg_lt_one p h1
  have ha : ‖a * z‖ < 1 := e1.symm ▸ norm_prime_cpow_neg_lt_one p h2
  have hb : ‖b * z‖ < 1 := e2.symm ▸ norm_prime_cpow_neg_lt_one p h3
  have hab : ‖a * b * z‖ < 1 := e3.symm ▸ norm_prime_cpow_neg_lt_one p h4
  have hq : 1 < (2 * s - α - β).re := by
    simp only [two_mul, Complex.sub_re, Complex.add_re] at h4 ⊢
    linarith
  have he : ‖a * b * z ^ 2‖ < 1 := e4.symm ▸ norm_prime_cpow_neg_lt_one p hq
  rw [sumOnPrimePows_apply]
  simp_rw [hterm]
  rw [ramanujan_local_geometric a b z hz ha hb hab hs, ← e4, ← e1, ← e2, ← e3,
    show (p : ℂ) ^ (-s) = z from rfl]
  field_simp [one_sub_ne_zero_of_norm_lt_one hz, one_sub_ne_zero_of_norm_lt_one ha,
    one_sub_ne_zero_of_norm_lt_one hb, one_sub_ne_zero_of_norm_lt_one hab,
    one_sub_ne_zero_of_norm_lt_one he]

/--
Ramanujan formula:
`ζ(s)ζ(s-α)ζ(s-β)ζ(s-α-β)=ζ(2s-α-β) ∑ σ_α(n)σ_β(n)n^(-s)`. -/
@[blueprint
  "zeta_mul_zeta_mul_zeta_mul_zeta_eq"
  (title := "zeta mul zeta mul zeta mul zeta eq")
  (statement := /-- Ramanujan formula: $\zeta(s)\zeta(s-\alpha)\zeta(s-\beta)\zeta(s-\alpha-\beta)=\zeta(2s-\alpha-\beta) \sum_{n=1}^{\infty} \sigma_\alpha(n)\sigma_\beta(n)n^{-s}$ for $\Re(s) > 1$, $\Re(s-\alpha) > 1$, $\Re(s-\beta) > 1$, and $\Re(s-\alpha-\beta) > 1$.
  \begin{verbatim}
  This is IK (1.28).
  \end{verbatim}
   -/)
  (proof := /--
  Absolute convergence follows by bounding the coefficients with the fourfold divisor function
  and a power of the index. At each prime, the divisor sums over prime powers are finite
  geometric sums. Their generating series gives the product of the four zeta Euler factors
  divided by the factor at $2s-\alpha-\beta$. Taking the Euler products gives the identity.
  -/)]
theorem zeta_mul_zeta_mul_zeta_mul_zeta_eq (α β s : ℂ) (h1 : 1 < s.re) (h2 : 1 < (s - α).re)
    (h3 : 1 < (s - β).re) (h4 : 1 < (s - α - β).re) :
    riemannZeta s * riemannZeta (s - α) * riemannZeta (s - β) * riemannZeta (s - α - β) =
      riemannZeta (2 * s - α - β) *
      LSeries (fun n ↦ σᴿ α n * σᴿ β n) s := by
  have hmul : (toArithmeticFunction (fun n ↦ σᴿ α n * σᴿ β n)).IsMultiplicative := by
    convert (isMultiplicative_sigmaR (s := α)).pmul (isMultiplicative_sigmaR (s := β)) using 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [toArithmeticFunction]
    · simp [toArithmeticFunction, hn]
  have hF : HasProd (fun p : Primes ↦
      sumOnPrimePows (LSeries.term (fun n ↦ σᴿ α n * σᴿ β n) s) p)
      (LSeries (fun n ↦ σᴿ α n * σᴿ β n) s) := by
    apply EulerProduct.eulerProduct_hasProd
    · simp [LSeries.term, isMultiplicative_sigmaR.1]
    · exact fun h ↦ LSeries.term_isMultiplicative_if_fun_isMultiplicative hmul s h
    · exact (LSeriesSummable_sigmaR_product α β s h1 h2 h3 h4).norm
    · exact LSeries.term_zero _ s
  have hq : 1 < (2 * s - α - β).re := by
    simp only [two_mul, Complex.sub_re, Complex.add_re] at h4 ⊢
    linarith
  have hl := (((riemannZeta_eulerProduct_hasProd h1).mul (riemannZeta_eulerProduct_hasProd h2)).mul
    (riemannZeta_eulerProduct_hasProd h3)).mul (riemannZeta_eulerProduct_hasProd h4)
  have hr := (riemannZeta_eulerProduct_hasProd hq).mul hF
  have heq := funext (fun p ↦ ramanujan_prime_eulerFactor α β s p h1 h2 h3 h4)
  rw [heq] at hr
  exact hl.unique hr


end ArithmeticFunction
