/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Integration reference: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, ReasBook, ReasBook Team, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import ReasLib.Analysis.Calculus.DerivativeSign
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Characterizations and estimates for the real logarithm

`LogAxioms` packages the derivative, order, range, endpoint, and
algebraic laws of the logarithm. `Real.log` satisfies these laws, and
any two functions satisfying them agree on positive arguments.

The analytic lemmas compute the second derivative of a logarithmic
composition, minimize `log v + a / v` over positive `v` for
positive `a`, and compare lower bounds for powers with bounds on
`n * (1 - r)`. Logarithms of successive positive ratios telescope
to the logarithm of the endpoint ratio. This gives bounds for
accumulated iteration counts in constrained minimization. The module
also defines the pointwise logarithmic transform of a real-valued
function.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 5, Section 5.4.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapters 2 and 7.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

@[expose] public section

open Set Filter

/-- A real function satisfies the normalized logarithm laws on positive arguments:
its derivative is the reciprocal, it is strictly increasing and surjective there,
has the logarithmic endpoint limits, and respects products and rational powers. -/
def LogAxioms (L : ℝ → ℝ) : Prop :=
  L 1 = 0 ∧
    (∀ x > 0, HasDerivAt L (1 / x) x) ∧
    StrictMonoOn L (Set.Ioi 0) ∧
    Function.Surjective (fun x : Set.Ioi (0 : ℝ) => L x) ∧
    Tendsto L (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
    Tendsto L atTop atTop ∧
    (∀ {x y}, 0 < x → 0 < y → L (x * y) = L x + L y) ∧
    (∀ {q : ℚ} {x}, 0 < x → L (Real.rpow x q) = (q : ℝ) * L x)

/-- The real logarithm satisfies the normalized logarithm laws on positive arguments. -/
lemma log_satisfies_LogAxioms : LogAxioms Real.log := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    simpa [one_div] using (Real.hasDerivAt_log hx')
  · simpa using Real.strictMonoOn_log
  · intro y
    refine ⟨⟨Real.exp y, Real.exp_pos y⟩, ?_⟩
    simp
  · simpa using Real.tendsto_log_nhdsGT_zero
  · simpa using Real.tendsto_log_atTop
  · intro x y hx hy
    simpa using (Real.log_mul (ne_of_gt hx) (ne_of_gt hy))
  · intro q x hx
    simpa using (Real.log_rpow (x := x) (y := (q : ℝ)) hx)

/-- A function satisfying the logarithm laws agrees with the real logarithm at every positive argument. -/
lemma logAxioms_eq_log_on_pos {L : ℝ → ℝ} (hL : LogAxioms L) {x : ℝ} (hx : 0 < x) :
    L x = Real.log x := by
  rcases hL with ⟨hL1, hderiv, -, -, -, -, -, -⟩
  have hypos_of_mem : ∀ y ∈ Set.uIcc (1 : ℝ) x, 0 < y := by
    intro y hy
    rcases le_total 1 x with hle | hge
    · have hy' : y ∈ Set.Icc (1 : ℝ) x := by
        simpa [Set.uIcc_of_le hle] using hy
      exact lt_of_lt_of_le zero_lt_one hy'.1
    · have hy' : y ∈ Set.Icc x 1 := by
        simpa [Set.uIcc_of_ge hge] using hy
      exact lt_of_lt_of_le hx hy'.1
  have hderiv' : ∀ y ∈ Set.uIcc (1 : ℝ) x, HasDerivAt L (1 / y) y := by
    intro y hy
    exact hderiv y (hypos_of_mem y hy)
  have hne : ∀ y : ℝ, y ∈ Set.uIcc (1 : ℝ) x → y ≠ 0 := by
    intro y hy
    exact ne_of_gt (hypos_of_mem y hy)
  have hint :
      IntervalIntegrable (fun y : ℝ => 1 / y) MeasureTheory.volume (1 : ℝ) x := by
    simpa using
      (intervalIntegral.intervalIntegrable_one_div (μ := MeasureTheory.volume) (a := (1 : ℝ))
        (b := x) (f := fun y => y) hne continuousOn_id)
  have hInt : ∫ y in (1 : ℝ)..x, (1 / y) = L x - L 1 := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := x) (f := L)
        (f' := fun y => 1 / y) hderiv' hint)
  have hInt' : L x - L 1 = ∫ y in (1 : ℝ)..x, (1 / y) := by
    simpa using hInt.symm
  have hInt'' : L x = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := by
    calc
      L x = L x - L 1 + L 1 := (sub_add_cancel (L x) (L 1)).symm
      _ = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := by simp [hInt']
  have hlog : ∫ y in (1 : ℝ)..x, (1 / y) = Real.log x := by
    simpa using (integral_one_div_of_pos (a := (1 : ℝ)) (b := x) (ha := zero_lt_one) (hb := hx))
  calc
    L x = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := hInt''
    _ = ∫ y in (1 : ℝ)..x, (1 / y) := by simp [hL1]
    _ = Real.log x := hlog

/-- Two functions satisfying the logarithm laws agree at every positive argument. -/
lemma logAxioms_unique_on_pos {L₁ L₂ : ℝ → ℝ} (hL₁ : LogAxioms L₁) (hL₂ : LogAxioms L₂)
    {x : ℝ} (hx : 0 < x) : L₁ x = L₂ x := by
  calc
    L₁ x = Real.log x := logAxioms_eq_log_on_pos hL₁ hx
    _ = L₂ x := (logAxioms_eq_log_on_pos hL₂ hx).symm

/-- There exists a real function satisfying the logarithm laws, unique on positive arguments. -/
theorem exists_unique_log_function :
    ∃ L : ℝ → ℝ, LogAxioms L ∧ ∀ L', LogAxioms L' → ∀ {x}, 0 < x → L' x = L x := by
  refine ⟨Real.log, log_satisfies_LogAxioms, ?_⟩
  intro L' hL' x hx
  exact logAxioms_eq_log_on_pos hL' hx

namespace Real

/-- The quadratic estimate from the rational lower bound for log(1+x). -/
theorem sub_half_sq_lt_log_one_add {x : ℝ} (hx : 0 < x) :
    x - x ^ 2 / 2 < log (1 + x) := by
  refine lt_of_le_of_lt ?_ (lt_log_one_add_of_pos hx)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hx 3]

/-- The chord between 0 and b gives a lower bound for x ↦ log(1-x). -/
theorem mul_log_one_sub_le_log_one_sub {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (hb : b < 1) :
    x / b * log (1 - b) ≤ log (1 - x) := by
  rcases (hx.trans hxb).eq_or_lt with rfl | hb'
  · simp [show x = 0 by linarith]
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 - b ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr hb)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one)
    (div_nonneg hx hb'.le) (sub_nonneg.mpr ((div_le_one hb').mpr hxb)) (by ring)
  simpa only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one,
    show x / b * (1 - b) + (1 - x / b) = 1 - x by field_simp; ring] using h

open scoped Topology in
/-- If `f` tends to zero along `l` and is eventually positive, its negative
logarithm tends to positive infinity along `l`. -/
lemma tendsto_neg_log_of_pos {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hfpos : ∀ᶠ i in l, 0 < f i) :
    Tendsto (fun i ↦ -Real.log (f i)) l atTop := by
  exact tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hf, hfpos⟩))

/-- For `a > 0`, the scalar objective `v ↦ log v + a / v` on positive `v` is minimized at `v = a`. -/
lemma log_add_one_le_log_add_div (a v : ℝ) (ha : 0 < a) (hv : 0 < v) :
    Real.log a + 1 ≤ Real.log v + a / v := by
  have hratio : 0 < a / v := by
    positivity
  -- Apply the standard tangent-line upper bound for `log` to the ratio `a / v`.
  have hlog : Real.log (a / v) ≤ a / v - 1 := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div ha.ne' hv.ne'] at hlog
  linarith

/-- `log t ≤ t / e`, the tangent bound at `t = e`. -/
lemma log_le_div_exp_one {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / exp 1 := by
  have h := Real.log_le_sub_one_of_pos (x := t / exp 1) (by positivity)
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

/-- If `F` is twice continuously differentiable at `α` and `F α > 0`, the second derivative
of `Real.log ∘ F` at `α` is `F'' / F - (F')² / F²`, evaluated at `α`. -/
lemma iteratedDeriv_two_log_comp_of_pos {F : ℝ → ℝ} {α : ℝ}
    (hF : ContDiffAt ℝ 2 F α) (hF_pos : 0 < F α) :
    iteratedDeriv 2 (fun β ↦ Real.log (F β)) α =
      iteratedDeriv 2 F α / F α - (deriv F α) ^ 2 / (F α) ^ 2 := by
  have hlog : ContDiffAt ℝ 2 Real.log (F α) := (Real.contDiffAt_log).2 hF_pos.ne'
  -- Apply the second-derivative chain rule to `Real.log ∘ F`.
  change iteratedDeriv 2 (Real.log ∘ F) α =
    iteratedDeriv 2 F α / F α - (deriv F α) ^ 2 / (F α) ^ 2
  calc
    iteratedDeriv 2 (Real.log ∘ F) α
        = iteratedDeriv 2 Real.log (F α) * deriv F α ^ 2 +
            deriv Real.log (F α) * iteratedDeriv 2 F α := by
            simpa using iteratedDeriv_comp_two (g := Real.log) (f := F) hlog hF
    _ = (-(F α ^ 2)⁻¹) * deriv F α ^ 2 + (F α)⁻¹ * iteratedDeriv 2 F α := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
    _ = iteratedDeriv 2 F α / F α - (deriv F α) ^ 2 / (F α) ^ 2 := by
          field_simp [hF_pos.ne']
          ring

/-- For a sequence `Δ` positive through index `N + 1`, summing the logarithms of the
consecutive ratios `Δ k / Δ (k + 1)` from `0` through `N` gives the logarithm of
the endpoint ratio `Δ 0 / Δ (N + 1)`. -/
theorem sum_range_log_div_eq_log_div
    (N : ℕ) (Δ : ℕ → ℝ) (hΔ_pos : ∀ k ≤ N + 1, 0 < Δ k) :
    Finset.sum (Finset.range (N + 1)) (fun k ↦ Real.log (Δ k / Δ (k + 1))) =
      Real.log (Δ 0 / Δ (N + 1)) := by
  calc
    Finset.sum (Finset.range (N + 1)) (fun k ↦ Real.log (Δ k / Δ (k + 1))) =
        Finset.sum (Finset.range (N + 1)) (fun k ↦ Real.log (Δ k) - Real.log (Δ (k + 1))) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simpa using
            (Real.log_div
              (hΔ_pos k (Nat.le_trans (Nat.le_of_lt_succ <| Finset.mem_range.mp hk) <|
                Nat.le_succ N)).ne'
              (hΔ_pos (k + 1) (Nat.succ_le_succ <| Nat.le_of_lt_succ <|
                Finset.mem_range.mp hk)).ne')
    _ = Real.log (Δ 0) - Real.log (Δ (N + 1)) := by
          simpa using Finset.sum_range_sub' (fun k ↦ Real.log (Δ k)) (N + 1)
    _ = Real.log (Δ 0 / Δ (N + 1)) := by
          symm
          simpa using
            (Real.log_div (hΔ_pos 0 <| Nat.zero_le (N + 1)).ne' (hΔ_pos (N + 1) <|
              Nat.le_refl _).ne')

/-- If `Δ` is positive through index `N + 1` and each cost `j k` through index `N`
is at most `c + a * Real.log (Δ k / Δ (k + 1))`, the total cost is at most
`(N + 1) * c + a * Real.log (Δ 0 / Δ (N + 1))`. -/
theorem sum_range_le_const_add_mul_log_ratio
    (N : ℕ) (j Δ : ℕ → ℝ) (c a : ℝ)
    (hΔ_pos : ∀ k ≤ N + 1, 0 < Δ k)
    (hj_bound : ∀ k ≤ N, j k ≤ c + a * Real.log (Δ k / Δ (k + 1))) :
    Finset.sum (Finset.range (N + 1)) j ≤
      (N + 1 : ℝ) * c + a * Real.log (Δ 0 / Δ (N + 1)) := by
  calc
    Finset.sum (Finset.range (N + 1)) j ≤
        Finset.sum (Finset.range (N + 1)) (fun k ↦ c + a * Real.log (Δ k / Δ (k + 1))) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      exact hj_bound k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = (N + 1 : ℝ) * c + a * Real.log (Δ 0 / Δ (N + 1)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, sum_range_log_div_eq_log_div N Δ hΔ_pos]

/-- For positive stage values through index `N + 1`, a step bound on `j k` with constant
term `1 + Real.sqrt Qf * Real.log (2 * (L - μ) / (κ * μ))` and logarithmic coefficient
`Real.sqrt Qf` bounds the total cost by `N + 1` times the constant term plus that coefficient
times the logarithm of the endpoint ratio. -/
theorem sum_range_le_log_ratio_bound
    (N : ℕ) (j Δ : ℕ → ℝ) (Qf L μ κ : ℝ)
    (hΔ_pos : ∀ k ≤ N + 1, 0 < Δ k)
    (hj_bound : ∀ k ≤ N,
      j k ≤ 1 + Real.sqrt Qf * Real.log (2 * (L - μ) / (κ * μ)) +
        Real.sqrt Qf * Real.log (Δ k / Δ (k + 1))) :
    Finset.sum (Finset.range (N + 1)) j ≤
      (N + 1 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (L - μ) / (κ * μ))) +
        Real.sqrt Qf * Real.log (Δ 0 / Δ (N + 1)) := by
  exact sum_range_le_const_add_mul_log_ratio N j Δ
    (1 + Real.sqrt Qf * Real.log (2 * (L - μ) / (κ * μ))) (Real.sqrt Qf) hΔ_pos hj_bound

/-- A positive lower bound on `r^n` controls the logarithmic defect
`n * (1 - r)`. -/
lemma nat_mul_one_sub_le_neg_log_of_le_pow {r c : ℝ} {n : ℕ}
    (hr_nonneg : 0 ≤ r) (hc_pos : 0 < c) (hc_le : c ≤ r ^ n) :
    (n : ℝ) * (1 - r) ≤ -Real.log c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc_le_one : c ≤ 1 := by simpa using hc_le
    have hlog_nonpos : Real.log c ≤ 0 := Real.log_nonpos hc_pos.le hc_le_one
    have hneg_nonneg : 0 ≤ -Real.log c := by linarith
    simpa using hneg_nonneg
  · have hr_pow_pos : 0 < r ^ n := lt_of_lt_of_le hc_pos hc_le
    have hr_ne_zero : r ≠ 0 := by
      intro hr_zero
      rw [hr_zero, zero_pow hn.ne'] at hr_pow_pos
      exact lt_irrefl _ hr_pow_pos
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne_zero)
    have hlog_le :
        Real.log c ≤ (n : ℝ) * (r - 1) := by
      calc
        Real.log c ≤ Real.log (r ^ n) := Real.log_le_log hc_pos hc_le
        _ = (n : ℝ) * Real.log r := by
          rw [← Real.rpow_natCast, Real.log_rpow hr_pos]
        _ ≤ (n : ℝ) * (r - 1) := by
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) (by positivity)
    linarith

open scoped Topology in
/-- A positive bound on `n * (1 - rₙ)` for `ℕ+`-indexed terms keeps
the powers `rₙ^n` uniformly away from `0`. -/
lemma exists_pos_eventually_le_pnat_pow_of_mul_one_sub_le
    {r : ℕ+ → ℝ} {C : ℝ}
    (hbound : ∀ n : ℕ+, (n : ℝ) * (1 - r n) ≤ C) :
    ∃ c > 0, ∀ᶠ n : ℕ+ in atTop, c ≤ r n ^ (n : ℕ) := by
  have hmodelNat :
      Tendsto (fun n : ℕ ↦ (1 - C / n) ^ n) atTop (𝓝 (Real.exp (-C))) := by
    -- Proof comment: compare with the standard exponential model `(1 - C / n)^n → e^{-C}`.
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-C)
  have hmodel :
      Tendsto (fun n : ℕ+ ↦ (1 - C / n) ^ (n : ℕ)) atTop (𝓝 (Real.exp (-C))) := by
    exact hmodelNat.comp tendsto_PNat_val_atTop_atTop
  have hmodelEventually :
      ∀ᶠ n : ℕ+ in atTop, Real.exp (-C) / 2 < (1 - C / n) ^ (n : ℕ) := by
    have hhalf_lt : Real.exp (-C) / 2 < Real.exp (-C) := by
      have hexp_pos : 0 < Real.exp (-C) := Real.exp_pos (-C)
      nlinarith
    exact hmodel.eventually (Ioi_mem_nhds hhalf_lt)
  have hlarge :
      ∀ᶠ n : ℕ+ in atTop, C < (n : ℝ) := by
    have hcast : Tendsto (fun n : ℕ+ ↦ (n : ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    exact hcast.eventually_gt_atTop C
  refine ⟨Real.exp (-C) / 2, by positivity, ?_⟩
  filter_upwards [hmodelEventually, hlarge] with n hmodeln hnlarge
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast n.pos
  have hdefect : 1 - r n ≤ C / n := by
    rw [le_div_iff₀ hnpos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbound n
  have hbase_le : 1 - C / n ≤ r n := by
    linarith
  have hbase_nonneg : 0 ≤ 1 - C / n := by
    have hdiv_lt : C / n < 1 := by
      rw [div_lt_iff₀ hnpos]
      linarith
    linarith
  have hpow_le : (1 - C / n) ^ (n : ℕ) ≤ r n ^ (n : ℕ) := by
    exact pow_le_pow_left₀ hbase_nonneg hbase_le (n : ℕ)
  -- Proof comment: the explicit exponential model transfers to `rₙ^n` through monotonicity.
  exact le_trans (le_of_lt hmodeln) hpow_le


/-- Cancellation between the two reciprocal logarithms gives a sharp
lower bound, approached as t tends to zero from the right. -/
theorem one_lt_symmetric_inv_log {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    1 < 1 / log (1 + t) + 1 / log (1 - t) := by
  let G (x : ℝ) := 2*x + (1-x) * log (1-x) - (1+x) * log (1+x)
  have hG (u : ℝ) (hu : 0 < u) (hu' : u < 1) : 0 < G u := by
    apply pos_of_pos_deriv (g := fun x ↦ -log (1-x^2)) hu (by simp [G])
    · intro x hx
      have hp : 0 < 1+x := by linarith [hx.1]
      have hm := sub_pos.mpr (hx.2.trans_lt hu')
      have h := hasDerivAt_id' x
      have hp' := h.const_add 1
      have hm' := h.const_sub 1
      convert! ((h.const_mul 2).add (hm'.mul (hm'.log hm.ne'))).sub
        (hp'.mul (hp'.log hp.ne')) using 1
      rw [show 1 - x^2 = (1-x)*(1+x) by ring, log_mul hm.ne' hp.ne']
      field_simp
      ring
    · intro x hx
      have hx' := hx.2.trans hu'
      have h0 := hx.1
      exact neg_pos.mpr (log_neg (by nlinarith) (by nlinarith))
  let F (x : ℝ) := log (1+x) * log (1-x) - (log (1+x) + log (1-x))
  have hF : 0 < F t := by
    apply pos_of_pos_deriv (g := fun x ↦ G x / ((1+x)*(1-x))) ht (by simp [F])
    · intro x hx
      have hp : 0 < 1+x := by linarith [hx.1]
      have hm := sub_pos.mpr (hx.2.trans_lt ht')
      have h := hasDerivAt_id' x
      have hp' := (h.const_add 1).log hp.ne'
      have hm' := (h.const_sub 1).log hm.ne'
      convert! (hp'.mul hm').sub (hp'.add hm') using 1
      unfold G
      field_simp
      ring
    · intro x hx
      have hx' := hx.2.trans ht'
      exact div_pos (hG x hx.1 hx') (mul_pos (by linarith [hx.1]) (sub_pos.mpr hx'))
  have hp := log_pos (show 1 < 1+t by linarith)
  have hm := log_neg (sub_pos.mpr ht') (show 1-t < 1 by linarith)
  rw [div_add_div _ _ hp.ne' hm.ne, one_mul, mul_one, lt_div_iff_of_neg
    (mul_neg_of_pos_of_neg hp hm), one_mul, add_comm (log (1 - t))]
  exact sub_pos.mp hF

end Real

/-- For positive natural numbers `a` and `b`, the square root of the logarithm of their product
is at most the sum of the square roots of their logarithms. -/
lemma sqrt_log_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.sqrt (Real.log (a * b)) ≤ Real.sqrt (Real.log a) + Real.sqrt (Real.log b) := by
  by_cases ha2 : a ≤ 1
  · have ha1 : a = 1 := le_antisymm ha2 ha
    simp [ha1]
  by_cases hb2 : b ≤ 1
  · have hb1 : b = 1 := le_antisymm hb2 hb
    simp [hb1]
  push Not at ha2 hb2
  -- log(a*b) = log a + log b
  have hlog_mul : Real.log ((a : ℝ) * (b : ℝ)) = Real.log (a : ℝ) + Real.log (b : ℝ) := by
    apply Real.log_mul
    · exact Nat.cast_ne_zero.mpr (by omega : a ≠ 0)
    · exact Nat.cast_ne_zero.mpr (by omega : b ≠ 0)
  rw [hlog_mul]
  -- √(x + y) ≤ √x + √y for x, y ≥ 0 (this follows from squaring both sides)
  have hlog_a_nonneg : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by norm_cast)
  have hlog_b_nonneg : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by norm_cast)
  -- Use √(x + y) ≤ √x + √y which holds when x, y ≥ 0
  -- Proof: √(x + y)² = x + y ≤ x + 2√(xy) + y = (√x + √y)²
  have key : Real.log (a : ℝ) + Real.log (b : ℝ) ≤
      (Real.sqrt (Real.log a) + Real.sqrt (Real.log b))^2 := by
    have hsq_a : Real.sqrt (Real.log (a : ℝ))^2 = Real.log (a : ℝ) := Real.sq_sqrt hlog_a_nonneg
    have hsq_b : Real.sqrt (Real.log (b : ℝ))^2 = Real.log (b : ℝ) := Real.sq_sqrt hlog_b_nonneg
    have hsq : (Real.sqrt (Real.log (a : ℝ)) + Real.sqrt (Real.log (b : ℝ)))^2 =
        Real.log (a : ℝ) + 2 * Real.sqrt (Real.log (a : ℝ)) * Real.sqrt (Real.log (b : ℝ)) + Real.log (b : ℝ) := by
      ring_nf
      rw [hsq_a, hsq_b]
    rw [hsq]
    have h_cross_nonneg : 0 ≤ 2 * Real.sqrt (Real.log (a : ℝ)) * Real.sqrt (Real.log (b : ℝ)) := by positivity
    linarith
  calc Real.sqrt (Real.log (a : ℝ) + Real.log (b : ℝ))
    _ ≤ Real.sqrt ((Real.sqrt (Real.log a) + Real.sqrt (Real.log b))^2) := Real.sqrt_le_sqrt key
    _ = |Real.sqrt (Real.log a) + Real.sqrt (Real.log b)| := Real.sqrt_sq_eq_abs _
    _ = Real.sqrt (Real.log a) + Real.sqrt (Real.log b) := abs_of_nonneg (by positivity)

universe u

/-- The logarithmic transform of a real-valued function `ψ` is its pointwise composition
with the total real logarithm, sending `x` to `Real.log (ψ x)`. -/
noncomputable def logarithmicTransform {X : Type u} (ψ : X → ℝ) : X → ℝ :=
  Real.log ∘ ψ

/-- The logarithmic transform is exactly composition of `ψ` with the real logarithm. -/
theorem logarithmicTransform_def {X : Type u} (ψ : X → ℝ) :
    logarithmicTransform ψ = Real.log ∘ ψ :=
  rfl

/-- The logarithmic transform is computed pointwise by taking the real logarithm of `ψ`. -/
@[simp] theorem logarithmicTransform_apply {X : Type u} (ψ : X → ℝ) (x : X) :
    logarithmicTransform ψ x = Real.log (ψ x) :=
  rfl

/-- For positive endpoints `Δ0`, `Δfinal`, and `ε` and a positive common ratio
`2 * (Qf - 1) / x`, combining the terminal and accumulated cost bounds adds their
constant terms and replaces the two logarithms of endpoint ratios by `Real.log (Δ0 / ε)`. -/
private theorem combine_terminal_and_accumulated_log_bounds
    (N : ℕ) (jStar accumulatedCost Δfinal Δ0 Qf x ε : ℝ)
    (hconst_pos : 0 < 2 * (Qf - 1) / x)
    (hΔ0 : 0 < Δ0) (hΔfinal : 0 < Δfinal) (hε : 0 < ε)
    (hjStar_bound :
      jStar ≤
        1 + Real.sqrt Qf * Real.log ((2 * (Qf - 1) * Δfinal) / (x * ε)))
    (hsum_bound :
      accumulatedCost ≤
        (N + 1 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)) +
          Real.sqrt Qf * Real.log (Δ0 / Δfinal)) :
    jStar + accumulatedCost ≤
      (N + 2 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)) +
        Real.sqrt Qf * Real.log (Δ0 / ε) := by
  let c : ℝ := 1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)
  have hx_ne : x ≠ 0 := by
    intro hx
    simp [hx] at hconst_pos
  have hinitial_ratio_pos : 0 < Δ0 / Δfinal := div_pos hΔ0 hΔfinal
  have hterminal_ratio_pos : 0 < Δfinal / ε := div_pos hΔfinal hε
  -- Split the terminal logarithm into the common constant part and the final endpoint ratio.
  have hlog_jStar :
      Real.log ((2 * (Qf - 1) * Δfinal) / (x * ε)) =
        Real.log (2 * (Qf - 1) / x) + Real.log (Δfinal / ε) := by
    calc
      Real.log ((2 * (Qf - 1) * Δfinal) / (x * ε)) =
          Real.log ((2 * (Qf - 1) / x) * (Δfinal / ε)) := by
            congr 1
            field_simp [hx_ne, hε.ne']
      _ = Real.log (2 * (Qf - 1) / x) + Real.log (Δfinal / ε) := by
            rw [Real.log_mul hconst_pos.ne' hterminal_ratio_pos.ne']
  -- Recombine the initial and terminal endpoint ratios into the endpoint ratio `Δ0 / ε`.
  have hlog_total :
      Real.log (Δ0 / Δfinal) + Real.log (Δfinal / ε) =
        Real.log (Δ0 / ε) := by
    calc
      Real.log (Δ0 / Δfinal) + Real.log (Δfinal / ε) =
          Real.log ((Δ0 / Δfinal) * (Δfinal / ε)) := by
            symm
            rw [Real.log_mul hinitial_ratio_pos.ne' hterminal_ratio_pos.ne']
      _ = Real.log (Δ0 / ε) := by
            congr 1
            field_simp [hΔfinal.ne', hε.ne']
  have hjStar_bound' :
      jStar ≤ c + Real.sqrt Qf * Real.log (Δfinal / ε) := by
    calc
      jStar ≤
          1 +
            Real.sqrt Qf *
              (Real.log (2 * (Qf - 1) / x) + Real.log (Δfinal / ε)) := by
                simpa [hlog_jStar] using hjStar_bound
      _ = c + Real.sqrt Qf * Real.log (Δfinal / ε) := by
            simp [c]
            ring
  calc
    jStar + accumulatedCost ≤
        (c + Real.sqrt Qf * Real.log (Δfinal / ε)) +
          ((N + 1 : ℝ) * c + Real.sqrt Qf * Real.log (Δ0 / Δfinal)) := by
            exact add_le_add hjStar_bound' (by simpa [c] using hsum_bound)
    _ = (N + 2 : ℝ) * c +
          (Real.sqrt Qf * Real.log (Δ0 / Δfinal) +
            Real.sqrt Qf * Real.log (Δfinal / ε)) := by
          ring
    _ = (N + 2 : ℝ) * c +
          Real.sqrt Qf *
            (Real.log (Δ0 / Δfinal) + Real.log (Δfinal / ε)) := by
          ring
    _ = (N + 2 : ℝ) * c + Real.sqrt Qf * Real.log (Δ0 / ε) := by
          rw [hlog_total]
    _ = (N + 2 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)) +
          Real.sqrt Qf * Real.log (Δ0 / ε) := by
          simp [c]

/-- Suppose `x ∈ (0, 2 * (Qf - 1))`, the tolerance `ε` is positive, and `Δ` is
positive through index `N + 1`. If the stage costs `j k` obey the consecutive
log-ratio bounds and `jStar` obeys the terminal bound with `Δ (N + 1)`, then
their total is at most `(N + 2) * (1 + √Qf * log (2 * (Qf - 1) / x))` plus
`√Qf * log (Δ 0 / ε)`. -/
-- Proof sketch: first specialize `Real.sum_range_le_log_ratio_bound` with `L = Q_f`,
-- `μ = 1`, and `κ = x` to obtain the accumulated bound for `∑_{k=0}^N j(k)`.
-- Then combine that estimate with the assumed terminal bound for `j^*` and use `Real.log_mul`
-- to eliminate the intermediate quantity `Δ_{N+1}` from the final logarithm.
theorem constrainedMinimization_totalIterationCount_le_logarithmic_bound
    (N : ℕ) (j : ℕ → ℝ) (jStar : ℝ) (Δ : ℕ → ℝ) (Qf x ε : ℝ)
    (hx : x ∈ Set.Ioo (0 : ℝ) (2 * (Qf - 1)))
    (hε : 0 < ε)
    (hΔ_pos : ∀ ⦃k : ℕ⦄, k ≤ N + 1 → 0 < Δ k)
    (hjStar_bound :
      jStar ≤
        1 + Real.sqrt Qf * Real.log ((2 * (Qf - 1) * Δ (N + 1)) / (x * ε)))
    (hj_bound :
      ∀ ⦃k : ℕ⦄, k ≤ N →
        j k ≤
          1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x) +
            Real.sqrt Qf * Real.log (Δ k / Δ (k + 1))) :
    jStar + Finset.sum (Finset.range (N + 1)) j ≤
      (N + 2 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)) +
        Real.sqrt Qf * Real.log (Δ 0 / ε) := by
  have hsum_bound :
      Finset.sum (Finset.range (N + 1)) j ≤
        (N + 1 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)) +
          Real.sqrt Qf * Real.log (Δ 0 / Δ (N + 1)) := by
    have hΔ_pos' : ∀ k ≤ N + 1, 0 < Δ k := fun k hk ↦ hΔ_pos hk
    have hj_bound' :
        ∀ k ≤ N,
          j k ≤
            1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / (x * 1)) +
              Real.sqrt Qf * Real.log (Δ k / Δ (k + 1)) := by
      intro k hk
      simpa [mul_one] using hj_bound hk
    simpa [mul_one] using Real.sum_range_le_log_ratio_bound N j Δ Qf Qf 1 x hΔ_pos' hj_bound'
  -- The interval hypothesis provides the positive logarithm domain needed by the helper theorem.
  have hQf_sub_pos : 0 < Qf - 1 := by
    nlinarith [hx.1, hx.2]
  have hconst_pos : 0 < 2 * (Qf - 1) / x := by
    exact div_pos (mul_pos two_pos hQf_sub_pos) hx.1
  have hDelta0 : 0 < Δ 0 := by
    exact hΔ_pos (show 0 ≤ N + 1 by simp)
  have hdeltaFinal : 0 < Δ (N + 1) := by
    exact hΔ_pos (Nat.le_refl _)
  -- Finish by combining the accumulated sum estimate with the assumed terminal bound.
  exact
    combine_terminal_and_accumulated_log_bounds
      N jStar (Finset.sum (Finset.range (N + 1)) j) (Δ (N + 1)) (Δ 0) Qf x ε
      hconst_pos hDelta0 hdeltaFinal hε hjStar_bound hsum_bound
