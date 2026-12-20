/-
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

import ReasLib.NumberTheory.Chebyshev.Lcm
import ReasLib.NumberTheory.ArithmeticFunction.Moebius
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.PNTAnalysis
import ReasLib.NumberTheory.LSeries.ZetaZeroFreeRegion

/-!
# The classical prime number theorem

The logarithmic zero-free region supplies the input to the general Mellin
estimate. A two-logarithm saving for Chebyshev's function transfers to
the summatory Möbius and Liouville functions by convolution. These estimates
are independent of the critical-line theorem.
-/

open Filter Asymptotics Real
open scoped Chebyshev

@[blueprint "StrongPNT"
  (title := "The strong prime number theorem")
  (statement := /--
    We have $\sum_{n \leq x}\Lambda(n)=x+O(x \exp(-c(\log x)^{1/2}))$ for some $c>0$.
  -/)
  (proof := /-- Apply \ref{GenStrengthPNT} to the logarithmic zero-free
    region of \ref{LogDerivZetaUniformLogBound}. -/)
  (latexEnv := "theorem")]
theorem StrongPNT : ∃ c > 0,
    (ψ - id) =O[atTop] fun x : ℝ ↦ x * exp (-c * log x ^ ((1 : ℝ) / 2)) := by
  obtain ⟨A, h⟩ := riemannZeta.exists_classical_logDerivRegion
  have hA := h.width.1
  obtain ⟨c, hc, hc'⟩ := exists_between
    (show 0 < (2 * A) ^ (1 / (1 + 1 : ℝ)) / 2 by positivity)
  exact ⟨c, hc, by simpa only [one_add_one_eq_two] using (h.psi_sub_id_isLittleO hc').isBigO⟩

namespace Chebyshev

/-- Any fixed logarithmic saving for the second Chebyshev function. -/
theorem psi_sub_id_isLittleO_div_log_rpow (p : ℝ) :
    (ψ - id) =o[atTop] fun x : ℝ ↦ x / log x ^ p := by
  obtain ⟨c, hc, h⟩ := StrongPNT
  exact h.trans_isLittleO (Real.isLittleO_mul_exp_log_rpow_div id p hc (by norm_num))

/-- The same logarithmic savings hold for the first Chebyshev function. -/
theorem theta_sub_id_isLittleO_div_log_rpow (p : ℝ) :
    (θ - id) =o[atTop] fun x : ℝ ↦ x / log x ^ p := by
  refine theta_sub_id_isLittleO_of_psi (psi_sub_id_isLittleO_div_log_rpow p) ?_
  have hl := isLittleO_log_rpow_rpow_atTop p (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ((isBigO_refl (fun x ↦ √x / log x ^ p) atTop).mul_isLittleO hl).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have h := rpow_pos_of_pos (log_pos hx) p
    exact div_mul_cancel₀ _ h.ne'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← sqrt_eq_rpow, div_mul_eq_mul_div, mul_self_sqrt hx]

/-- Every eventually positive window dominating x / (log x)^p up to a
constant has the expected weighted prime count. -/
theorem theta_increment_div_log_rpow {p : ℝ} (hp : 0 ≤ p) {u : ℝ → ℝ}
    (hu : ∀ᶠ x in atTop, 0 < u x) (ho : (fun x ↦ x / log x ^ p) =O[atTop] u) :
    (fun x ↦ θ (x + u x) - θ x) ~[atTop] u ∧
    ∀ᶠ x in atTop, HasPrimeInInterval x (u x) :=
  theta_increment_of_isLittleO (theta_sub_id_isLittleO_div_log_rpow p) hu ho
    (ho.div_log_rpow_add hp hu)

/-- An unconditional short interval for every fixed nonnegative exponent. -/
theorem exists_prime_in_log_interval {p : ℝ} (hp : 0 ≤ p) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, HasPrimeInInterval x (x / log x ^ p) := by
  have hu : ∀ᶠ x : ℝ in atTop, 0 < x / log x ^ p := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (zero_lt_one.trans hx) (rpow_pos_of_pos (log_pos hx) p)
  exact eventually_atTop.mp (theta_increment_div_log_rpow hp hu (isBigO_refl _ _)).2

/-- The same scale controls consecutive gaps. -/
theorem prime_gap_isLittleO_div_log_rpow {p : ℝ} (hp : 0 ≤ p) :
    (fun n ↦ (nth_prime_gap n : ℝ)) =o[atTop]
      fun n ↦ (nth_prime n : ℝ) / log (nth_prime n) ^ p := by
  have hg : ∀ᶠ x : ℝ in atTop, 0 < x / log x ^ p :=
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
      div_pos (zero_lt_one.trans hx) (rpow_pos_of_pos (log_pos hx) p)
  exact prime_gap_isLittleO_of_theta (theta_sub_id_isLittleO_div_log_rpow p) hg
    (fun hu ho ↦ ho.div_log_rpow_add hp hu)

end Chebyshev

namespace ArithmeticFunction

/-- A logarithmic saving in the Mertens function from the classical zero-free region. -/
theorem summatory_moebius_isBigO_div_log :
    (fun x : ℝ ↦ (moebius.summatory x : ℝ)) =O[atTop] fun x ↦ x / Real.log x := by
  apply summatory_moebius_isBigO_of_psi
  simpa only [Real.rpow_two] using (Chebyshev.psi_sub_id_isLittleO_div_log_rpow 2).isBigO

/-- The same saving for Liouville follows by summing over square divisors. -/
theorem summatory_liouville_isBigO_div_log :
    (fun x : ℝ ↦ (liouville.summatory x : ℝ)) =O[atTop] fun x ↦ x / Real.log x := by
  rw [liouville_eq_powDivisorConvolution]
  refine summatory_powDivisorConvolution_two_isBigO_div_log ?_ (fun _ ↦ abs_moebius_le_one)
    summatory_moebius_isBigO_div_log
  intro n
  simp [zeta_apply]
  split <;> norm_num

end ArithmeticFunction

namespace Chebyshev

theorem psi_isEquivalent : ψ ~[atTop] (id : ℝ → ℝ) := by
  simpa only [rpow_zero, div_one] using! (psi_sub_id_isLittleO_div_log_rpow 0)

@[blueprint "chebyshev-asymptotic"
  (title := "chebyshev-asymptotic")
  (statement := /--
  One has
  $$ \sum_{p \leq x} \log p = x + o(x).$$
  -/)
  (proof := /--
  From the prime number theorem we already have
  $$ \sum_{n \leq x} \Lambda(n) = x + o(x)$$
  so it suffices to show that
  $$ \sum_{j \geq 2} \sum_{p^j \leq x} \log p = o(x).$$
  Only the terms with $j \leq \log x / \log 2$ contribute, and each $j$ contributes at most
  $\sqrt{x} \log x$ to the sum, so the left-hand side is $O( \sqrt{x} \log^2 x ) = o(x)$ as
  required.
  -/)]
theorem theta_isEquivalent : θ ~[atTop] (id : ℝ → ℝ) := by
  simpa only [rpow_zero, div_one] using! (theta_sub_id_isLittleO_div_log_rpow 0)

/-- Any fixed power of the common denominator of 1,...,n is eventually bounded
by the geometric progression with base a, provided exp(q) < a. -/
theorem eventually_lcmUpto_pow_le {q : ℕ} {a : ℝ} (ha : exp q < a) :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ^ q ≤ a ^ n := by
  have hp := (exp_pos _).trans ha
  have hπ : Tendsto (fun n : ℕ ↦ ψ n / (n : ℝ)) atTop (nhds 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp
      (psi_isEquivalent.comp_tendsto tendsto_natCast_atTop_atTop)
    exact (eventually_gt_atTop 0).mono fun n hn ↦ (Nat.cast_pos.mpr hn).ne'
  have h := (hπ.const_mul (q : ℝ)).eventually
    (gt_mem_nhds (show (q : ℝ) * 1 < log a by rw [mul_one, lt_log_iff_exp_lt hp]; exact ha))
  filter_upwards [eventually_gt_atTop 0, h] with n hn h
  rw [Nat.lcmUpto_pow_le_iff hp, mul_comm (n : ℝ), ← div_le_iff₀ (Nat.cast_pos.mpr hn),
    mul_div_assoc]
  exact h.le

end Chebyshev

section

open ArithmeticFunction hiding log
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

attribute [blueprint "mun"
  (statement := /-- We have $|\sum_{n \leq x} \mu(n)/n| \leq 1$. -/)
  (proof := /--
    Take $N=\lfloor x\rfloor$. For $N>0$, summing Möbius inversion gives
    $\sum_{n \leq N} \mu(n) \lfloor N/n\rfloor = 1$.
    The fractional part vanishes at $n=N$, so the total rounding error is
    at most $N-1$. Divide by $N$ to obtain the claim.
  -/)
  (latexEnv := "proposition")]
  ArithmeticFunction.abs_sum_moebius_div_le_one

private theorem isLittleO_sum_range_floor_of_le_one {u : ℕ → ℤ}
    (hs : (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (u n : ℝ)) =o[atTop] id)
    (hu : ∀ n, |u n| ≤ 1) :
    (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, u n) =o[atTop] id := by
  have hn : (fun x : ℝ ↦ (u ⌊x⌋₊ : ℝ)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
    rw [one_mul, norm_one, Real.norm_eq_abs]
    exact_mod_cast hu ⌊x⌋₊
  have h := IsLittleO.sum_range_floor_of_sum_Ioc (u := fun n ↦ (u n : ℝ)) hs
    (isLittleO_const_id_atTop _) (hn.trans_isLittleO (isLittleO_const_id_atTop 1))
  apply IsLittleO.of_norm_left
  simpa only [← Int.cast_sum, Int.norm_cast_real] using h.norm_left

@[blueprint
  "mu-pnt"
  (title := "Möbius form of the prime number theorem")
  (statement := /-- We have $\sum_{n \leq x} \mu(n) = o(x)$. -/)
  (proof := /--
    Set $M(x)=\sum_{n\le x}\mu(n)$. Möbius inversion gives
    $$M(x)\log x=\sum_{k\le x}\mu(k)(\log(x/k)-\psi(x/k)).$$
    The logarithmic term costs at most $x$ by the exponential series.
    Replacing $\psi(y)$ by $y$ costs $o(x\log x)$ by the harmonic sum bound
    and the prime number theorem. Apply \ref{mun} to the main term.
  -/)
  (proofUses := ["mun"])
  (latexEnv := "proposition")]
theorem ArithmeticFunction.moebius_sum_range_isLittleO : (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, μ n) =o[atTop] fun x ↦ x := by
  refine isLittleO_sum_range_floor_of_le_one ?_ (fun _ ↦ abs_moebius_le_one)
  simpa only [summatory, Int.cast_sum] using summatory_moebius_isLittleO_of_psi Chebyshev.psi_isEquivalent

@[blueprint
  "lambda-pnt"
  (statement := /-- We have $\sum_{n \leq x} \lambda(n) = o(x)$. -/)
  (proof := /--
    Since $\lambda(n)=\sum_{d^2\mid n}\mu(n/d^2)$, its partial sum is
    $\sum_d M(x/d^2)$. Divide by $x$. Each summand tends to zero by
    \ref{mu-pnt} and is bounded by $1/d^2$, so dominated convergence applies.
  -/)
  (proofUses := ["mu-pnt"])
  (latexEnv := "proposition")]
theorem ArithmeticFunction.liouville_sum_range_isLittleO : (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, (-1) ^ (Ω n)) =o[atTop] fun x ↦ x := by
  refine isLittleO_sum_range_floor_of_le_one ?_ (fun n ↦ by simp [abs_pow])
  refine (summatory_liouville_isLittleO_of_psi Chebyshev.psi_isEquivalent).congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [summatory, Int.cast_sum]
  exact sum_congr rfl fun n hn ↦ by rw [liouville_apply (mem_Ioc.mp hn).1.ne']

@[blueprint
  "mu-pnt-alt"
  (title := "Alternate Möbius form of the prime number theorem")
  (statement := /-- We have $\sum_{n \leq x} \mu(n)/n = o(1)$. -/)
  (proof := /--
    In the floor sum from \ref{mun}, split at $x/K$ for a fixed positive
    integer $K$. The tail is $\sum_{k<K}(M(x/k)-M(x/K))$, hence $o(x)$
    by \ref{mu-pnt}. The first part has rounding error at most $x/K$.
    Divide by $x$ and then let $K$ tend to infinity.
  -/)
  (proofUses := ["mu-pnt", "mun"])
  (latexEnv := "proposition")]
theorem ArithmeticFunction.moebius_div_sum_range_isLittleO : (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, (μ n : ℝ) / n) =o[atTop] fun _ ↦ (1 : ℝ) := by
  refine IsLittleO.sum_range_floor_of_sum_Ioc (u := fun n ↦ (μ n : ℝ) / n)
    (sum_moebius_div_isLittleO_of_psi Chebyshev.psi_isEquivalent) ?_ ?_
  · simp
  rw [isLittleO_one_iff]
  refine squeeze_zero_norm (a := fun x : ℝ ↦ 1 / (⌊x⌋₊ : ℝ)) (fun x ↦ ?_) ?_
  · rw [norm_div, Real.norm_natCast, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one) (by positivity)
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)

end
