/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Architect
import ReasLib.MeasureTheory.Integral.IntervalIntegral.Summation
import ReasLib.NumberTheory.ArithmeticFunction.Summatory
import ReasLib.NumberTheory.LSeries.PowerDivisors
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# Counting squarefree integers

The Möbius expansion of the squarefree indicator groups lattice points
`d² k ≤ x` by either coordinate. The integral of the resulting summatory
function gives the main term `x / ζ(2)`. Sampling at integers and subtracting
that integral gives a midpoint expansion valid for every splitting index.
-/

namespace ArithmeticFunction

open Real Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

@[blueprint
  "Q-def"
  (title := "Q")
  (statement := /-- $Q(x)$ is the number of squarefree integers $\leq x$. -/)]
noncomputable def squarefreeCounting (x : ℝ) : ℕ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, if Squarefree n then 1 else 0

@[blueprint
  "R-def"
  (title := "R")
  (statement := /-- $R(x) = Q(x) - x / \zeta(2)$. -/)]
noncomputable def squarefreeError (x : ℝ) : ℝ := squarefreeCounting x - x / (riemannZeta 2).re

blueprint_comment /--
Write $M(x) = \sum_{n \le x} \mu(n)$ for the Mertens function.
-/

/-- Group the square divisors first. The zero input is allowed. -/
theorem squarefreeCounting_eq_sum_moebius_mul_div (x : ℝ) :
    (squarefreeCounting x : ℤ) =
      ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), μ d * (⌊x⌋₊ / d ^ 2 : ℕ) := by
  have hq : (squarefreeCounting x : ℤ) = (moebius.ppow 2).summatory x := by
    simp only [squarefreeCounting, summatory, Nat.cast_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [ppow_apply (by decide : 0 < 2), moebius_sq]
    split <;> simp
  rw [hq, moebius_ppow_two_eq_powDivisorConvolution, summatory_powDivisorConvolution_two]
  simp only [summatory_zeta, ← Nat.cast_pow, Nat.floor_div_natCast]

@[blueprint
  "mobius-lemma-1-sub"
  (title := "Mobius Lemma 1, initial step")
  (statement := /--
    For any $x>0$, $$Q(x) = \sum_{k\leq x} M\left(\sqrt{\frac{x}{k}}\right)$$.
  -/)
  (proof := /--
    We compute
    $$Q(x) = \sum_{n\leq x} \sum_{d: d^2|n} \mu(d) = \sum_{k, d: k d^2\leq x} \mu(d)$$
    giving the claim.
  -/)
  (latexEnv := "sublemma")
  (discussion := 526)]
theorem squarefreeCounting_eq_sum_mertens {x : ℝ} (hx : 0 ≤ x) :
    (squarefreeCounting x : ℤ) = ∑ k ∈ Ioc 0 ⌊x⌋₊, moebius.summatory (√(x / k)) := by
  have hi (n : ℕ) : Ioc 0 n = Icc 1 n := (Finset.Icc_succ_left_eq_Ioc 0 n).symm
  have hrect (d k : ℕ) (hk : 0 < k) (hd : 0 < d) :
      k ≤ ⌊x⌋₊ / d ^ 2 ↔ d ≤ ⌊√(x / k)⌋₊ := by
    have h := mem_Ioc_div_sq_iff (u := k) hx d
    rw [Set.mem_Ioc, mem_Ioc, and_iff_right (Nat.cast_pos.mpr hk), and_iff_right hd,
      le_div_iff₀ (by positivity)] at h
    rw [Nat.le_div_iff_mul_le (pow_pos hd _), Nat.le_floor_iff hx, Nat.cast_mul,
      Nat.cast_pow, h]
  rw [squarefreeCounting_eq_sum_moebius_mul_div, hi]
  have he (d N : ℕ) : μ d * N = ∑ _k ∈ Icc 1 N, μ d := by
    simp [sum_const, Nat.card_Icc, mul_comm]
  simp only [summatory, hi, he]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨a.2, a.1⟩) (fun a _ ↦ ⟨a.2, a.1⟩) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    obtain ⟨⟨hd, _⟩, hk, h⟩ := h
    exact ⟨⟨hk, h.trans (Nat.div_le_self _ _)⟩, hd, (hrect d k hk hd).mp h⟩
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    obtain ⟨⟨hk, _⟩, hd, h⟩ := h
    have hkd := (hrect d k hk hd).mpr h
    have hdn := (Nat.one_le_div_iff (pow_pos (show 0 < d from hd) 2)).mp (hk.trans hkd)
    exact ⟨⟨hd, Nat.le_sqrt.mpr (by simpa only [sq] using hdn)⟩, hk, hkd⟩

/-- The Mertens summand vanishes outside its range of integration. -/
theorem mertens_sqrt_div_eq_zero {x u : ℝ} (hx : 0 ≤ x) (hu : u ∉ Set.Ioc 0 x) :
    moebius.summatory (√(x / u)) = 0 :=
  sum_sqrt_div_eq_zero_of_notMem_Ioc hx μ hu

/-- The integral computes the density term exactly, including at `x = 0`. -/
theorem integrable_mertens_sqrt_div {x : ℝ} (hx : 0 ≤ x) :
    let f u := (moebius.summatory (√(x / u)) : ℝ)
    Integrable f ∧ (∫ u, f u) = x / (riemannZeta 2).re := by
  have hs : HasSum (fun n : ℕ ↦ (μ n : ℝ) / (n : ℝ) ^ 2) (riemannZeta 2).re⁻¹ := by
    simpa using hasSum_moebius_div_rpow (s := 2) (by norm_num)
  have ha : Summable fun n : ℕ ↦ ‖(μ n : ℝ)‖ / (n : ℝ) ^ 2 := by
    simpa only [norm_div, norm_pow, Real.norm_natCast] using hs.summable.norm
  have h := integrable_hasSum_sqrt_div hx (fun n ↦ (μ n : ℝ)) ha
  have hs' := (hs.mul_left x).congr_fun (g := fun n : ℕ ↦ (x / (n : ℝ)^2) • (μ n : ℝ))
    (fun n ↦ by rw [smul_eq_mul]; ring)
  simpa only [summatory, Int.cast_sum, div_eq_mul_inv] using And.intro h.1 (h.2.unique hs')

@[blueprint
  "mobius-lemma-1"
  (title := "Mobius Lemma 1")
  (statement := /--
    For any $x>0$,
    \begin{equation}\label{eq:antenor}
    R(x) = \sum_{k\leq x} M\left(\sqrt{\frac{x}{k}}\right) -
      \int_0^x M\left(\sqrt{\frac{x}{u}}\right) du.
    \end{equation}
  -/)
  (proof := /--
    The equality is immediate from Theorem \ref{mobius-lemma-1-sub} and exchanging the order of
    $\sum$ and $\int$, as is justified by
    $\sum_n |\mu(n)|\int_0^{x/n^2} du \leq \sum_n x/n^2 < \infty$.
    $$\int_0^x M\left(\sqrt{\frac{x}{u}}\right) du = \int_0^x \sum_{n\leq \sqrt{\frac{x}{u}}}
    \mu(n) du = \sum_n \mu(n) \int_0^{\frac{x}{n^2}} du = x \sum_n \frac{\mu(n)}{n^2}
    = \frac{x}{\zeta(2)}.$$
  -/)
  (latexEnv := "lemma")
  (discussion := 527)]
theorem squarefreeError_eq_sum_sub_integral {x : ℝ} (hx : 0 ≤ x) :
    squarefreeError x = (∑ k ∈ Ioc 0 ⌊x⌋₊, (moebius.summatory (√(x / k)) : ℝ)) -
      ∫ u in 0..x, (moebius.summatory (√(x / u)) : ℝ) := by
  rw [intervalIntegral.integral_of_le hx, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by rw [mertens_sqrt_div_eq_zero hx hu, Int.cast_zero]),
    (integrable_mertens_sqrt_div hx).2, squarefreeError]
  exact congrArg (· - x / (riemannZeta 2).re) (by exact_mod_cast squarefreeCounting_eq_sum_mertens hx)

@[blueprint
  "mobius-lemma-2"
  (title := "Mobius Lemma 2")
  (statement := /--
    For any $x>0$ and any integer $K\geq 0$,
    \begin{equation}\label{eq:singdot}
    \begin{aligned}
    R(x) &= \sum_{k\leq K} M\left(\sqrt{\frac{x}{k}}\right)  -
    \int_0^{K+\frac{1}{2}} M\left(\sqrt{\frac{x}{u}}\right) du \\
    &-\sum_{K < k\leq x+1} \int_{k-\frac{1}{2}}^{k+\frac{1}{2}}
      \left(M\left(\sqrt{\frac{x}{u}}\right) -M\left(\sqrt{\frac{x}{k}}\right)\right) du
    \end{aligned}
    \end{equation}
  -/)
  (proof := /--
    Apply the midpoint error formula to Lemma \ref{mobius-lemma-1}.
    Since $M(\sqrt{x/u})$ vanishes for $u>x$, the last interval may extend
    past $x$ and the sum of errors is empty for $K>x$.
  -/)
  (latexEnv := "lemma")
  (discussion := 530)]
theorem squarefreeError_eq_sum_midpoint_error {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    squarefreeError x = (∑ k ∈ range (K + 1), (moebius.summatory (√(x / k)) : ℝ)) -
      (∫ u in 0..(K + 1/2), (moebius.summatory (√(x / u)) : ℝ)) -
      ∑ k ∈ Ico (K + 1) (⌊x⌋₊ + 2),
        ∫ u in (k - 1/2)..(k + 1/2), (moebius.summatory (√(x / u)) - moebius.summatory (√(x / k)) : ℝ) := by
  have hz : ∀ u ∉ Set.Ioc 0 x, (moebius.summatory (√(x / u)) : ℝ) = 0 :=
    fun _ hu ↦ by rw [mertens_sqrt_div_eq_zero hx hu, Int.cast_zero]
  rw [squarefreeError_eq_sum_sub_integral hx, intervalIntegral.integral_of_le hx,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact intervalIntegral.sum_sub_integral_eq_sum_midpoint_error hx
    (integrable_mertens_sqrt_div hx).1 hz K

end ArithmeticFunction
