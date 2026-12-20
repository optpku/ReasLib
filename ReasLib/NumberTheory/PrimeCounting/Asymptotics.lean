/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.PrimeNumberTheoremAnd.StrongPNT
import ReasLib.NumberTheory.LogarithmicIntegral.PrimeCounting

/-!
# Asymptotics of prime counts and indices

Abel summation transfers the asymptotic for θ to prime counting.
Evaluating it along the sequence of primes gives the asymptotic inverse.
Taking a difference of two dilations gives the count in a fixed ratio interval.
-/

open Nat hiding log
open Real Filter Asymptotics Finset
open scoped Chebyshev

theorem Nat.primeCounting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← primesLE_card_eq_primeCounting, primesLE_eq_filter_Icc_one]
  simpa using card_filter_le (Icc 1 n) Nat.Prime

/-- The excess prime count above y is bounded by the Chebyshev mass divided
by log y. No asymptotic theorem or rounding of y is needed. -/
theorem Chebyshev.primeCounting_sub_le_theta_div_log {x y : ℝ} (hy : 1 < y) :
    _root_.pi x - _root_.pi y ≤ θ x / log y := by
  by_cases h : x ≤ y
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr (monotone_primeCounting (floor_mono h)))).trans
      (div_nonneg (theta_nonneg _) (log_pos hy).le)
  have hs := primesLE_mono (floor_mono (le_of_not_ge h))
  rw [le_div_iff₀ (log_pos hy), _root_.pi, _root_.pi,
    ← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting,
    ← Nat.cast_sub (card_le_card hs), ← card_sdiff_of_subset hs, ← nsmul_eq_mul, ← sum_const,
    theta_eq_sum_primesLE]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
  · intro p hp
    obtain ⟨hp, hp'⟩ := mem_sdiff.mp hp
    refine log_le_log (zero_lt_one.trans hy) (le_of_not_gt fun h ↦ hp' ?_)
    exact mem_primesLE.mpr ⟨le_floor h.le, prime_of_mem_primesLE hp⟩
  · intro p hp _
    exact log_nonneg (by exact_mod_cast (prime_of_mem_primesLE hp).one_le)

theorem Chebyshev.primeCounting_le_sqrt_add {x : ℝ} (hx : 1 < x) :
    _root_.pi x ≤ √x + 2 * x * log 4 / log x := by
  have h := primeCounting_sub_le_theta_div_log (x := x) (y := √x) (by simpa using sqrt_lt_sqrt zero_le_one hx)
  have hπ : _root_.pi (√x) ≤ √x :=
    (Nat.cast_le.mpr (primeCounting_le_self _)).trans (floor_le (sqrt_nonneg x))
  have h₀ := (zero_lt_one.trans hx).le
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add hπ ?_)
  rw [log_sqrt h₀, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [theta_le_log4_mul_x h₀]) (log_pos hx).le

namespace Chebyshev

@[blueprint
  (title := "primorial-bounds")
  (statement := /--
  We have
    $$ \prod_{p \leq x} p = \exp( x + o(x) )$$
  -/)
  (proof := /-- Exponentiate Theorem \ref{chebyshev-asymptotic}. -/)
  (latexEnv := "corollary")]
theorem primorial_asymptotic :
    ∃ E : ℝ → ℝ, E =o[atTop] id ∧
      ∀ x : ℝ, (primorial ⌊x⌋₊ : ℝ) = exp (x + E x) := by
  refine ⟨θ - id, theta_isEquivalent.isLittleO, fun x ↦ ?_⟩
  rw [Pi.sub_apply, id_eq, add_sub_cancel, theta_eq_log_primorial,
    exp_log (by exact_mod_cast primorial_pos _)]

@[blueprint "pi-alt"
  (title := "The prime number theorem in terms of prime counting")
  (statement := /-- We have $\pi(x)\sim x/\log x$. -/)
  (proof := /-- Abel summation gives $\theta(x)/\log x$ plus an integral
    of order $O(x/\log^2 x)$. Apply Theorem \ref{chebyshev-asymptotic}. -/)
  (latexEnv := "corollary")]
theorem primeCounting_isEquivalent : _root_.pi ~[atTop] fun x ↦ x / log x := by
  have h : (fun x : ℝ ↦ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun _ ↦ True), log p)
      ~[atTop] (fun x ↦ x * 1) := by
    simpa only [Finset.filter_true, ← Chebyshev.theta_eq_sum_primesLE, mul_one] using!
      Chebyshev.theta_isEquivalent
  simpa only [Finset.filter_true, Nat.primesLE_card_eq_primeCounting, mul_one, _root_.pi] using!
    Chebyshev.primeCounting_isEquivalent_of_theta (fun _ ↦ True) one_ne_zero h

@[blueprint "pi-asymp"
  (title := "The logarithmic integral and prime counting")
  (statement := /-- We have $\pi(x)\sim \operatorname{Li}(x)$ with
    $\operatorname{Li}(x)=\int_2^x dt/\log t$. -/)
  (proof := /-- Integration by parts gives $\operatorname{Li}(x)\sim x/\log x$.
    Apply Corollary \ref{pi-alt}. -/)
  (latexEnv := "corollary")]
theorem primeCounting_isEquivalent_Li : _root_.pi ~[atTop] Li :=
  primeCounting_isEquivalent.trans Li.isEquivalent.symm

/-- A single upper estimate on integers for later arithmetic applications. -/
theorem eventually_primeCounting_le_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) ≤ (1 + ε) * n / log n := by
  have h := (primeCounting_isEquivalent.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).isLittleO.bound hε
  filter_upwards [eventually_gt_atTop 1, h] with n hn h
  have hp : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  simp only [Pi.sub_apply, Function.comp_apply, _root_.pi, floor_natCast, Real.norm_eq_abs,
    abs_of_pos (div_pos (zero_lt_one.trans hp) hl)] at h
  rw [add_mul, add_div, one_mul, mul_div_assoc]
  linarith only [(le_abs_self _).trans h]

/-- The count at the zero-based prime index is n + 1. -/
theorem primeCounting_nth_prime (n : ℕ) : primeCounting (nth_prime n) = n + 1 :=
  count_nth_succ_of_infinite infinite_setOfPred_prime n

@[blueprint
  (title := "pn-asymptotic")
  (statement := /--
   One has
    $$ p_n = (1+o(1)) n \log n$$
  as $n \to \infty$.
  -/)
  (proof := /--
    Use Corollary \ref{pi-alt} to show that $n=\pi(p_n)\sim p_n/\log p_n$
    Taking logs gives $\log n \sim \log p_n - \log\log p_n \sim \log p_n$.
    Multiplying these gives $p_n\sim n\log n$ from which the result follows.
  -/)
  (latexEnv := "proposition")]
theorem nth_prime_isEquivalent :
    (fun n ↦ (nth_prime n : ℝ)) ~[atTop] fun n ↦ n * log n := by
  have ht : Tendsto (fun n ↦ (nth_prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nth_prime_atTop
  have hp (n : ℕ) : 1 < (nth_prime n : ℝ) := by exact_mod_cast (prime_nth_prime n).one_lt
  have hπ : (fun n ↦ nth_prime n / log (nth_prime n)) ~[atTop] fun n ↦ (n : ℝ) := by
    refine ((primeCounting_isEquivalent.comp_tendsto ht).symm.trans ?_)
    simpa only [Function.comp_def, _root_.pi, floor_natCast, primeCounting_nth_prime,
      cast_add, cast_one, Pi.add_apply] using!
      (IsEquivalent.refl.add_isLittleO (isLittleO_const_left.mpr
        (Or.inr (show Tendsto (fun n : ℕ ↦ ‖(n : ℝ)‖) atTop atTop from by
          simpa only [Real.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ)))))
        (w := fun _ ↦ (1 : ℝ)))
  have hl : (fun n ↦ log (nth_prime n)) ~[atTop] fun n ↦ log n := by
    refine IsEquivalent.trans ?_ (hπ.log tendsto_natCast_atTop_atTop)
    have h := isLittleO_log_id_atTop.comp_tendsto (tendsto_log_atTop.comp ht)
    refine (IsEquivalent.refl.sub_isLittleO h).symm.congr_right ?_
    exact Eventually.of_forall fun n ↦
      (log_div (zero_lt_one.trans (hp n)).ne' (log_pos (hp n)).ne').symm
  exact (hπ.mul hl).congr_left (Eventually.of_forall fun n ↦
    div_mul_cancel₀ _ (log_pos (hp n)).ne')

@[blueprint
  (title := "pn-pn-plus-one")
  (statement := /--
  We have $p_{n+1} - p_n = o(p_n)$
    as $n \to \infty$.
  -/)
  (proof := /-- Easy consequence of preceding proposition. -/)
  (latexEnv := "corollary")]
theorem prime_gap_isLittleO :
    (fun n ↦ (nth_prime_gap n : ℝ)) =o[atTop] fun n ↦ (nth_prime n : ℝ) := by
  simpa only [rpow_zero, div_one] using prime_gap_isLittleO_div_log_rpow (p := 0) le_rfl

theorem primeCounting_mul_isEquivalent {c : ℝ} (hc : 0 < c) :
    (fun x ↦ _root_.pi (c * x)) ~[atTop] fun x ↦ c * (x / log x) := by
  have hlog : (fun x ↦ log (c * x)) ~[atTop] log := by
    refine (IsEquivalent.refl.const_add_of_norm_tendsto_atTop (c := log c)
      (tendsto_atTop_mono (fun x ↦ Real.le_norm_self _) tendsto_log_atTop)).congr_left ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (log_mul hc.ne' hx.ne').symm
  refine (primeCounting_isEquivalent.comp_tendsto (tendsto_id.const_mul_atTop hc)).trans ?_
  exact ((IsEquivalent.refl (u := fun x : ℝ ↦ c * x)).div hlog).congr_right
    (Eventually.of_forall fun x ↦ mul_div_assoc c x (log x))

/-- Normalized counting function under a dilation, including the logarithm
of the original argument. -/
theorem tendsto_primeCounting_mul_log_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ _root_.pi (c * x) * log x / x) atTop (nhds c) := by
  have hn : ∀ᶠ x : ℝ in atTop, c * (x / log x) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (mul_pos hc (div_pos (zero_lt_one.trans hx) (log_pos hx))).ne'
  have h := (isEquivalent_iff_tendsto_one hn).mp (primeCounting_mul_isEquivalent hc)
  have ht := h.mul_const c
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards with x
  simp only [Pi.div_apply, ← mul_div_assoc]
  field_simp

@[blueprint
  "primeCounting-is-o-id"
  (statement := /-- We have $\pi(n)=o(n)$ as $n\to\infty$. -/)
  (proof := /-- Use the prime number theorem and $1/\log n\to 0$. -/)
  (latexEnv := "sublemma")]
theorem primeCounting_isLittleO :
    (fun n : ℕ ↦ (n.primeCounting : ℝ)) =o[atTop] fun n ↦ (n : ℝ) := by
  have h : (fun x : ℝ ↦ x / log x) =o[atTop] id := by
    refine isLittleO_iff_tendsto' (by filter_upwards with x hx; simp [show x = 0 from hx]) |>.mpr ?_
    refine Tendsto.congr' ?_ tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [div_right_comm x (log x) x, hx.ne']
  simpa only [Function.comp_def, _root_.pi, floor_natCast, id_eq] using
    (primeCounting_isEquivalent.isBigO.trans_isLittleO h).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Asymptotic count of primes in the interval (a x, b x]. -/
theorem primeCounting_sub_isEquivalent {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun x ↦ _root_.pi (b * x) - _root_.pi (a * x)) ~[atTop] fun x ↦ (b - a) * (x / log x) := by
  have hb := (primeCounting_mul_isEquivalent (ha.trans hab)).isLittleO.of_const_mul_right
  have ha' := (primeCounting_mul_isEquivalent ha).isLittleO.of_const_mul_right
  refine IsLittleO.isEquivalent (((hb.sub ha').const_mul_right (sub_pos.mpr hab).ne').congr
    (fun x ↦ ?_) (fun _ ↦ rfl))
  simp only [Pi.sub_apply]
  ring

@[blueprint
  (title := "prime-between")
  (statement := /-- For every $\eps>0$, there is a prime between $x$ and $(1+\eps)x$ for
  all sufficiently large $x$. -/)
  (proof := /-- Use Corollary \ref{pi-alt} to show that $\pi((1+\eps)x) - \pi(x)$ goes to infinity
  as $x \to \infty$. -/)
  (latexEnv := "corollary")]
theorem eventually_prime_between {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p < (1 + ε) * x := by
  have h := primeCounting_sub_isEquivalent (a := 1) (b := 1 + ε / 2) one_pos (by linarith)
  have ht := h.symm.tendsto_atTop (tendsto_div_log_atTop.const_mul_atTop (by linarith))
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (eventually_gt_atTop 0)] with x hx hπ
  rw [one_mul, sub_pos] at hπ
  have hp : HasPrimeInInterval x (ε / 2 * x) := by
    rw [HasPrimeInInterval.iff_pi_lt]
    simpa only [add_mul, one_mul] using hπ
  obtain ⟨p, hp, hl, hu⟩ := hp
  exact ⟨p, hp, hl, hu.trans_lt (by nlinarith)⟩

end Chebyshev
