/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.SourceCondition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturated bias limits for Tikhonov regularization

Square-damped partial sums converge to the undamped series as damping vanishes
and the cutoff grows. For exact spectral power laws in the saturated regime,
this yields the normalized Tikhonov bias limit and a pointwise remainder formula.
-/

public section

noncomputable section

open Filter
open scoped Topology BigOperators

namespace TikhonovEstimation

/-- For summable nonnegative coefficients `a` and nonnegative weights `d`, the
partial sums damped by `(1 + α * d k)⁻²` converge to the sum of `a` along any
filter where `α` tends to zero through eventually nonnegative values and the
cutoff `N` tends to infinity. -/
theorem tendsto_damped_partial_sum
    {ι : Type*} {l : Filter ι} {a d : ℕ → ℝ} (hs : Summable a)
    (ha : ∀ k, 0 ≤ a k) (hd : ∀ k, 0 ≤ d k)
    {α : ι → ℝ} {N : ι → ℕ} (hα : Tendsto α l (nhds 0))
    (hα_nonneg : ∀ᶠ x in l, 0 ≤ α x) (hN : Tendsto N l atTop) :
    Tendsto (fun x ↦ ∑ k ∈ Finset.range (N x), a k / (1 + α x * d k) ^ 2)
      l (nhds (∑' k, a k)) := by
  let f : ι → ℕ → ℝ := fun x k ↦ if k < N x then a k / (1 + α x * d k) ^ 2 else 0
  have hlim : ∀ k, Tendsto (fun x ↦ f x k) l (nhds (a k)) := by
    intro k
    have ht : Tendsto (fun x ↦ a k / (1 + α x * d k) ^ 2) l (nhds (a k)) := by
      have hdlim : Tendsto (fun x ↦ (1 + α x * d k) ^ 2) l (nhds (1 : ℝ)) := by
        simpa using (((hα.mul_const (d k)).const_add 1).pow 2)
      simpa only [Pi.div_apply, div_one] using! tendsto_const_nhds.div hdlim one_ne_zero
    apply ht.congr'
    filter_upwards [hN.eventually (eventually_gt_atTop k)] with x hx
    simp [f, hx]
  have hbound : ∀ᶠ x in l, ∀ k, ‖f x k‖ ≤ a k := by
    filter_upwards [hα_nonneg] with x hx k
    by_cases hk : k < N x
    · have hden : 1 ≤ 1 + α x * d k := by nlinarith [hd k]
      have hden_sq : 1 ≤ (1 + α x * d k) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ a k / (1 + α x * d k) ^ 2 :=
        div_nonneg (ha k) (sq_nonneg _)
      simp only [f, ite_eq_left hk, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact div_le_self (ha k) hden_sq
    · simpa only [f, ite_eq_right hk, norm_zero] using ha k
  have ht := tendsto_tsum_of_dominated_convergence hs hlim hbound
  have hfinite (x : ι) : ∑' k, f x k =
      ∑ k ∈ Finset.range (N x), a k / (1 + α x * d k) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (N x)) (fun k hk ↦ by
      have hk' : ¬ k < N x := by simpa only [Finset.mem_range] using hk
      simp [f, hk'])]
    apply Finset.sum_congr rfl
    intro k hk
    simp [f, Finset.mem_range.1 hk]
  simpa only [hfinite] using ht

private lemma scalar_normalized_bias_tendsto
    {ι : Type*} {l : Filter ι} {b c p q : ℝ} (hc : 0 < c)
    (hs : 2 * p - q < -1) {α : ι → ℝ} {N : ι → ℕ}
    (hα : Tendsto α l (nhds 0)) (hα_nonneg : ∀ᶠ x in l, 0 ≤ α x)
    (hN : Tendsto N l atTop) :
    Tendsto (fun x ↦ (b / c ^ 2) * ∑ k ∈ Finset.range (N x),
      ((k : ℝ) + 1) ^ (2 * p - q) / (1 + (α x / c) * ((k : ℝ) + 1) ^ p) ^ 2)
      l (nhds ((b / c ^ 2) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p - q))) := by
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * p - q)) := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_nat_rpow.2 hs).comp_injective Nat.succ_injective
  have h := tendsto_damped_partial_sum hsum
    (fun k ↦ Real.rpow_nonneg (by positivity) _) (d := fun k ↦ ((k : ℝ) + 1) ^ p / c)
    (fun k ↦ div_nonneg (Real.rpow_nonneg (by positivity) _) hc.le)
    hα hα_nonneg hN
  have ht := h.const_mul (b / c ^ 2)
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using ht

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {K : H →L[ℝ] F}

/-- Under the exact squared singular-value and Fourier-coefficient decay laws,
with `c > 0` and `2p - q < -1`, the coefficient of `α²` in the Tikhonov bias
converges to the squared `K* K` source norm. Along a common filter, `α` tends
to zero through eventually nonnegative values and the cutoff tends to infinity. -/
theorem normalizedBias_tendsto_of_saturation
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ} (hc : 0 < c)
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (hs : 2 * p - q < -1) {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {N : ι → ℕ} (hα : Tendsto α l (nhds 0))
    (hα_nonneg : ∀ᶠ x in l, 0 ≤ α x) (hN : Tendsto N l atTop) :
    Tendsto (fun x ↦ (b / c ^ 2) * ∑ k ∈ Finset.range (N x),
      ((k : ℝ) + 1) ^ (2 * p - q) /
        (1 + (α x / c) * ((k : ℝ) + 1) ^ p) ^ 2)
      l (nhds (adjointCompSourceNormSq S h_length fTrue)) := by
  rw [adjointCompSourceNormSq_eq_of_algebraicDecay S h_length fTrue h_singular h_fourier]
  exact scalar_normalized_bias_tendsto hc hs hα hα_nonneg hN

/-- Under the exact squared singular-value and Fourier-coefficient decay laws,
with `c > 0` and `2p - q < -1`, the finite Tikhonov bias equals `α²` times
the squared `K* K` source norm plus a remainder inside that factor. The remainder
tends to zero as `α` tends to zero through eventually nonnegative values and
the cutoff tends to infinity along a common filter. The identity holds at every
index, including where `α = 0`. -/
theorem saturatedBias_eq_sourceNormSq_add_vanishing
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ} (hc : 0 < c)
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (hs : 2 * p - q < -1) {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {N : ι → ℕ} (hα : Tendsto α l (nhds 0))
    (hα_nonneg : ∀ᶠ x in l, 0 ≤ α x) (hN : Tendsto N l atTop) :
    ∃ r : ι → ℝ, Tendsto r l (nhds 0) ∧ ∀ x,
      (α x) ^ 2 * (b / c ^ 2) * ∑ k ∈ Finset.range (N x),
        ((k : ℝ) + 1) ^ (2 * p - q) /
          (1 + (α x / c) * ((k : ℝ) + 1) ^ p) ^ 2 =
      (α x) ^ 2 * (adjointCompSourceNormSq S h_length fTrue + r x) := by
  let r : ι → ℝ := fun x ↦ (b / c ^ 2) * ∑ k ∈ Finset.range (N x),
    ((k : ℝ) + 1) ^ (2 * p - q) /
      (1 + (α x / c) * ((k : ℝ) + 1) ^ p) ^ 2 -
        adjointCompSourceNormSq S h_length fTrue
  refine ⟨r, ?_, ?_⟩
  · simpa only [sub_self] using
      (normalizedBias_tendsto_of_saturation S h_length fTrue hc h_singular h_fourier
        hs hα hα_nonneg hN).sub_const (adjointCompSourceNormSq S h_length fTrue)
  · intro x
    dsimp [r]
    ring

end TikhonovEstimation
