/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.PNat.Basic
import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tikhonov estimation benchmarks across saturation regimes

The nonsaturated and saturated parameter benchmarks are powers of the
noise variance divided by sample size, with coefficients expressed through
kernel moments and, in the saturated case, a squared source norm. The
critical parameter sequence is specified by a logarithmic root equation.
The module gives the corresponding expected squared error benchmarks for
all three regimes.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TikhonovEstimation

/-- The nonsaturated parameter prefactor `C₁` is the kernel-moment ratio weighted by
`c ^ (q / p) / b` and raised to the power `p / (p + q)`. -/
@[expose] def parameterConstantC1 (b c p q : ℝ) : ℝ :=
  ((c ^ (q / p) * KernelMoment.integral p 3 (2 * p)) /
      (b * KernelMoment.integral p 3 (2 * p - q))) ^ (p / (p + q))

/-- The nonsaturated parameter prefactor equals its closed formula in kernel moments. -/
theorem parameterConstantC1_def (b c p q : ℝ) :
    parameterConstantC1 b c p q =
      ((c ^ (q / p) * KernelMoment.integral p 3 (2 * p)) /
          (b * KernelMoment.integral p 3 (2 * p - q))) ^ (p / (p + q)) :=
  rfl

/-- The saturated parameter prefactor `C₂` raises the kernel moment scaled by
`c ^ (1 / p) / kStarKNormSq` to the power `p / (3 * p + 1)`. The input
`kStarKNormSq` represents the squared spectral source term for `K* K`. -/
@[expose] def parameterConstantC2 (c p kStarKNormSq : ℝ) : ℝ :=
  ((c ^ (1 / p) * KernelMoment.integral p 3 (2 * p)) / kStarKNormSq) ^
    (p / (3 * p + 1))

/-- The saturated parameter prefactor equals its closed formula in the kernel moment
and the squared spectral source term. -/
theorem parameterConstantC2_def (c p kStarKNormSq : ℝ) :
    parameterConstantC2 c p kStarKNormSq =
      ((c ^ (1 / p) * KernelMoment.integral p 3 (2 * p)) / kStarKNormSq) ^
        (p / (3 * p + 1)) :=
  rfl

/-- The right-hand side of the critical parameter equation is a kernel moment scaled
by the noise-to-sample-size ratio and the factors `b⁻¹`, `c²`, `c ^ (1 / p)`, and `p`. -/
@[expose] def criticalRootRhs (b c p σ : ℝ) (n : ℕ) : ℝ :=
  ((σ ^ 2) / (n : ℝ)) * b ^ (-1 : ℝ) * c ^ 2 * c ^ (1 / p) * p *
    KernelMoment.integral p 3 (2 * p)

/-- The nonsaturated error prefactor `C₃` combines the variance kernel moment and
the bias contribution expressed through a ratio of kernel moments. Their sum is
scaled by `c ^ (1 / p)` and `C₁ ^ (-(p + 1) / p)`. -/
@[expose] def errorConstantC3 (b c p q : ℝ) : ℝ :=
  c ^ (1 / p) * (parameterConstantC1 b c p q) ^ (-(p + 1) / p) *
    (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p) *
      (KernelMoment.integral p 2 (2 * p - q) / KernelMoment.integral p 3 (2 * p - q)))

/-- The critical error prefactor `C₄` scales the sum of the kernel moments with
orders and exponents `(2, p)` and `(3, 2 * p)` by `c ^ (1 / p)`. -/
@[expose] def errorConstantC4 (c p : ℝ) : ℝ :=
  c ^ (1 / p) * (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p))

/-- The squared spectral source term for the power-law model is the totalized sum
of the shifted powers `(k + 1) ^ (2 * p - q)`, scaled by `b / c²`. -/
@[expose] def scalarSourceNormSq (b c p q : ℝ) : ℝ :=
  (b / c ^ 2) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p - q)

/-- The saturated error prefactor `C₅` scales the sum of two kernel moments by
`c ^ (1 / p)` and the power `-(p + 1) / p` of the parameter prefactor determined
by the squared spectral source term `sourceNormSq`. -/
@[expose] def errorConstantC5 (c p sourceNormSq : ℝ) : ℝ :=
  c ^ (1 / p) * (parameterConstantC2 c p sourceNormSq) ^ (-(p + 1) / p) *
    (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p))

/-- A parameter `β` satisfies the critical root equation when its power weighted by
`-Real.log β` equals the scaled kernel moment at index `n`. -/
@[expose] def SatisfiesCriticalRootEquation (b c p σ : ℝ) (n : ℕ) (β : ℝ) : Prop :=
  -(β ^ ((3 * p + 1) / p)) * Real.log β = criticalRootRhs b c p σ n

/-- A sequence `βe` is a critical benchmark when it satisfies the logarithmic root
equation at all sufficiently large natural indices. -/
@[expose] def IsCriticalBenchmark (b c p σ : ℝ) (βe : ℕ → ℝ) : Prop :=
  ∀ᶠ n in Filter.atTop, SatisfiesCriticalRootEquation b c p σ n (βe n)

/-- The critical benchmark condition is equivalent to the logarithmic root equation
holding eventually along the supplied sequence. -/
@[simp] theorem isCriticalBenchmark_iff
    (b c p σ : ℝ) (βe : ℕ → ℝ) :
    IsCriticalBenchmark b c p σ βe ↔
      ∀ᶠ n in Filter.atTop, SatisfiesCriticalRootEquation b c p σ n (βe n) :=
  Iff.rfl

/-- The nonsaturated parameter benchmark scales `(σ² / n) ^ (p / (p + q))` by `C₁`. -/
@[expose] def nonsaturatedParameterBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ parameterConstantC1 b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))

/-- The saturated parameter benchmark scales `(σ² / n) ^ (p / (3 * p + 1))` by the
prefactor `C₂` determined by the squared spectral source term. -/
@[expose] def saturatedParameterBenchmark (c p σ kStarKNormSq : ℝ) : ℕ → ℝ :=
  fun n ↦
    parameterConstantC2 c p kStarKNormSq * (((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1)))

/-- The nonsaturated error benchmark scales `(σ² / n) ^ ((q - 1) / (p + q))` by `C₃`. -/
@[expose] def nonsaturatedErrorBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦
    errorConstantC3 b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q)))

/-- The critical error benchmark multiplies the power `-(p + 1) / p` of the
supplied parameter sequence by `C₄` and the noise-to-sample-size ratio. -/
@[expose] def criticalErrorBenchmark (c p σ : ℝ) (βe : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ errorConstantC4 c p * (σ ^ 2 / (n : ℝ)) * (βe n ^ (-(p + 1) / p))

/-- The saturated error benchmark scales `(σ² / n) ^ (2 * p / (3 * p + 1))` by
`C₅` evaluated at the squared source term for power-law decay. -/
@[expose] def saturatedErrorBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ errorConstantC5 c p (scalarSourceNormSq b c p q) *
    (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1)))

/-- At index `n`, the nonsaturated parameter benchmark is the power `p / (p + q)`
of the noise-to-sample-size ratio times the nonsaturated parameter prefactor. -/
@[simp] theorem nonsaturatedParameterBenchmark_apply
    (b c p q σ : ℝ) (n : ℕ) :
    nonsaturatedParameterBenchmark b c p q σ n =
      parameterConstantC1 b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) :=
  rfl

/-- At index `n`, the saturated parameter benchmark is the power `p / (3 * p + 1)`
of the noise-to-sample-size ratio times the saturated parameter prefactor. -/
@[simp] theorem saturatedParameterBenchmark_apply
    (c p σ kStarKNormSq : ℝ) (n : ℕ) :
    saturatedParameterBenchmark c p σ kStarKNormSq n =
      parameterConstantC2 c p kStarKNormSq * (((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1))) :=
  rfl

/-- At index `n`, the nonsaturated error benchmark is the power `(q - 1) / (p + q)`
of the noise-to-sample-size ratio times the nonsaturated error prefactor. -/
@[simp] theorem nonsaturatedErrorBenchmark_apply
    (b c p q σ : ℝ) (n : ℕ) :
    nonsaturatedErrorBenchmark b c p q σ n =
      errorConstantC3 b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q))) :=
  rfl

/-- At index `n`, the critical error benchmark is the power `-(p + 1) / p` of
`βe n` times the critical error prefactor and the noise-to-sample-size ratio. -/
@[simp] theorem criticalErrorBenchmark_apply
    (c p σ : ℝ) (βe : ℕ → ℝ) (n : ℕ) :
    criticalErrorBenchmark c p σ βe n =
      errorConstantC4 c p * (σ ^ 2 / (n : ℝ)) * (βe n ^ (-(p + 1) / p)) :=
  rfl

/-- At index `n`, the saturated error benchmark is the power `2 * p / (3 * p + 1)`
of the noise-to-sample-size ratio times the saturated error prefactor for the
squared source term in the power-law model. -/
@[simp] theorem saturatedErrorBenchmark_apply
    (b c p q σ : ℝ) (n : ℕ) :
    saturatedErrorBenchmark b c p q σ n =
      errorConstantC5 c p (scalarSourceNormSq b c p q) *
        (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1))) :=
  rfl

open Filter Set
open scoped Topology

variable (b c p q σ : ℝ)

/-- The nonsaturated parameter prefactor is positive for positive `b, c`
and `p, q > 1` in the nonsaturated regime. -/
lemma parameterConstantC1_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_nonsaturated : 2 * p - q > -1) :
    0 < parameterConstantC1 b c p q := by
  have h_p0 : 0 < p := by
    linarith [h_p]
  have hIntegralMain : 0 < KernelMoment.integral p 3 (2 * p) := by
    -- The `s = 2 * p` kernel moment is integrable because `p > 1`.
    exact
      KernelMoment.integral_pos_three h_p0
        (by nlinarith [h_p]) (by nlinarith [h_p])
  have hIntegralTail : 0 < KernelMoment.integral p 3 (2 * p - q) := by
    -- The nonsaturated condition gives the source-side decay inequality at `s = 2 * p - q`.
    exact
      KernelMoment.integral_pos_three h_p0
        (by nlinarith [h_nonsaturated]) (by nlinarith [h_p, h_q])
  rw [parameterConstantC1_def]
  have hBasePos :
      0 <
        (c ^ (q / p) * KernelMoment.integral p 3 (2 * p)) /
          (b * KernelMoment.integral p 3 (2 * p - q)) := by
    -- The ratio inside the outer real power has positive numerator and denominator.
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos h_c (q / p)) hIntegralMain)
      (mul_pos h_b hIntegralTail)
  exact Real.rpow_pos_of_pos hBasePos (p / (p + q))

/-- The saturated benchmark constant `C₂` is
positive for positive `c`, `p > 1`, and a positive squared source norm. -/
lemma parameterConstantC2_pos
    {sourceNormSq : ℝ}
    (h_c : 0 < c) (h_p : 1 < p)
    (h_sourceNormSq_pos : 0 < sourceNormSq) :
    0 < parameterConstantC2 c p sourceNormSq := by
  have h_p0 : 0 < p := by
    linarith [h_p]
  have hIntegralMain : 0 < KernelMoment.integral p 3 (2 * p) := by
    -- The same `s = 2 * p` positivity input drives the saturated benchmark constant.
    exact
      KernelMoment.integral_pos_three h_p0
        (by nlinarith [h_p]) (by nlinarith [h_p])
  rw [parameterConstantC2_def]
  have hBasePos :
      0 < (c ^ (1 / p) * KernelMoment.integral p 3 (2 * p)) / sourceNormSq := by
    -- The source-condition norm term only appears as a positive denominator.
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos h_c (1 / p)) hIntegralMain)
      h_sourceNormSq_pos
  exact Real.rpow_pos_of_pos hBasePos (p / (3 * p + 1))

/-- The nonsaturated benchmark is eventually positive,
so the ratio-to-one asymptotic-equivalence criterion applies. -/
lemma nonsaturatedParameterBenchmark_eventually_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : 2 * p - q > -1) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < nonsaturatedParameterBenchmark b c p q σ n := by
  have hC1_pos : 0 < parameterConstantC1 b c p q :=
    parameterConstantC1_pos (b := b) (c := c) (p := p) (q := q)
      h_b h_c h_p h_q h_nonsaturated
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := by
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hRatioPos : 0 < (σ ^ 2) / (n : ℝ) := by
    have hSigmaSqPos : 0 < σ ^ 2 := by
      nlinarith [sq_pos_of_pos h_σ]
    exact div_pos hSigmaSqPos hn_pos
  -- Expand the source benchmark and prove positivity factor by factor.
  rw [nonsaturatedParameterBenchmark_apply]
  exact mul_pos hC1_pos (Real.rpow_pos_of_pos hRatioPos (p / (p + q)))

/-- On the nonsaturated benchmark scale
`α_n = t_n * nonsaturatedParameterBenchmark ... n`, the quadrature step
`h_n = (α_n / c) ^ (1 / p)` tends to `0+` and the product `(n : ℝ) * h_n`
still diverges to `+∞` whenever `t_n → τ > 0`. -/
lemma nonsaturatedScaledStep_tendsto
    {tN : ℕ → ℝ} {τ : ℝ}
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_tN : Filter.Tendsto tN Filter.atTop (nhds τ))
    (hτ : 0 < τ) (h_nonsaturated : 2 * p - q > -1) :
    let hN : ℕ → ℝ :=
      fun n ↦ (((tN n * nonsaturatedParameterBenchmark b c p q σ n) / c) ^ (1 / p));
    Filter.Tendsto hN Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * hN n) Filter.atTop Filter.atTop := by
  let hN : ℕ → ℝ :=
    fun n ↦ (((tN n * nonsaturatedParameterBenchmark b c p q σ n) / c) ^ (1 / p))
  change
    Filter.Tendsto hN Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * hN n) Filter.atTop Filter.atTop
  let γ : ℝ := 1 / (p + q)
  let δ : ℝ := (p + q - 1) / (p + q)
  have hp0 : 0 < p := by
    linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hpq_pos : 0 < p + q := by
    linarith
  have hpq_ne : p + q ≠ 0 := ne_of_gt hpq_pos
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact one_div_pos.mpr hpq_pos
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have : 0 < p + q - 1 := by
      linarith
    exact div_pos this hpq_pos
  have hσsq_pos : 0 < σ ^ 2 := by
    nlinarith [sq_pos_of_pos h_σ]
  have hC1_pos : 0 < parameterConstantC1 b c p q :=
    parameterConstantC1_pos (b := b) (c := c) (p := p) (q := q)
      h_b h_c h_p h_q h_nonsaturated
  have h_tN_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < tN n := by
    exact h_tN.eventually (Ioi_mem_nhds hτ)
  have h_hN_eq :
      ∀ᶠ n : ℕ in Filter.atTop,
        hN n =
          (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
            (σ ^ 2) ^ γ * (n : ℝ) ^ (-γ) := by
    filter_upwards [h_tN_pos, Filter.Ici_mem_atTop 1] with n ht hn
    have hn_pos : 0 < (n : ℝ) := by
      exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hratio_pos : 0 < (σ ^ 2) / (n : ℝ) := by
      exact div_pos hσsq_pos hn_pos
    have hmain_pos :
        0 < (tN n * parameterConstantC1 b c p q) / c := by
      exact div_pos (mul_pos ht hC1_pos) h_c
    have hsplit :
        (tN n * (parameterConstantC1 b c p q *
            (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))))) / c =
          ((tN n * parameterConstantC1 b c p q) / c) *
            (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) := by
      field_simp [h_c.ne']
    -- Rewrite the benchmark step into a positive scalar factor times the pure
    -- sample-size power `n ^ (-1 / (p + q))`.
    dsimp [hN]
    rw [hsplit]
    calc
      ((((tN n * parameterConstantC1 b c p q) / c) *
          (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))) ^ (1 / p))
          =
        (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          ((((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) ^ (1 / p)) := by
            rw [Real.mul_rpow hmain_pos.le (le_of_lt (Real.rpow_pos_of_pos hratio_pos _))]
      _ =
        (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          (((σ ^ 2) / (n : ℝ)) ^ γ) := by
            congr 1
            rw [← Real.rpow_mul hratio_pos.le (p / (p + q)) (1 / p)]
            congr 1
            dsimp [γ]
            field_simp [hp_ne, hpq_ne]
      _ =
        (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          ((σ ^ 2) ^ γ * (n : ℝ) ^ (-γ)) := by
            rw [Real.div_rpow hσsq_pos.le hn_pos.le]
            have hdiv :
                (σ ^ 2) ^ γ / (n : ℝ) ^ γ =
                  (σ ^ 2) ^ γ * (n : ℝ) ^ (-γ) := by
              rw [div_eq_mul_inv]
              rw [show ((n : ℝ) ^ γ)⁻¹ = (n : ℝ) ^ (-γ) by
                rw [← Real.rpow_neg hn_pos.le]]
            rw [hdiv]
      _ =
        (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          (σ ^ 2) ^ γ * (n : ℝ) ^ (-γ) := by
            ring
  have h_base_tendsto :
      Filter.Tendsto
        (fun n ↦ (tN n * parameterConstantC1 b c p q) / c)
        Filter.atTop
        (nhds ((τ * parameterConstantC1 b c p q) / c)) := by
    -- The benchmark prefactor has a finite positive limit because `tN → τ`.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (h_tN.mul_const (parameterConstantC1 b c p q * c⁻¹))
  have h_base_pow_tendsto :
      Filter.Tendsto
        (fun n ↦ ((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p))
        Filter.atTop
        (nhds (((τ * parameterConstantC1 b c p q) / c) ^ (1 / p))) := by
    exact h_base_tendsto.rpow_const (Or.inr (by positivity : 0 ≤ 1 / p))
  have h_scale_tendsto :
      Filter.Tendsto
        (fun n ↦
          (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
            (σ ^ 2) ^ γ)
        Filter.atTop
        (nhds
          ((((τ * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
            (σ ^ 2) ^ γ)) := by
    -- The finite prefactor converges to a strictly positive constant.
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Filter.Tendsto.const_mul ((σ ^ 2) ^ γ) h_base_pow_tendsto)
  have h_scale_pos :
      0 <
        (((τ * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          (σ ^ 2) ^ γ := by
    refine mul_pos ?_ ?_
    · exact Real.rpow_pos_of_pos (div_pos (mul_pos hτ hC1_pos) h_c) (1 / p)
    · exact Real.rpow_pos_of_pos hσsq_pos γ
  have h_pow_tendsto_zero :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-γ)) Filter.atTop (nhds 0) := by
    exact (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  have h_hN_tendsto_zero :
      Filter.Tendsto hN Filter.atTop (nhds 0) := by
    have h_rhs :
        Filter.Tendsto
          (fun n ↦
            (((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
              (σ ^ 2) ^ γ * (n : ℝ) ^ (-γ))
          Filter.atTop (nhds 0) := by
      simpa using h_scale_tendsto.mul h_pow_tendsto_zero
    exact h_rhs.congr' (Filter.EventuallyEq.symm h_hN_eq)
  have h_hN_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < hN n := by
    filter_upwards [h_tN_pos, Filter.Ici_mem_atTop 1] with n ht hn
    have hn_pos : 0 < (n : ℝ) := by
      exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hratio_pos : 0 < (σ ^ 2) / (n : ℝ) := by
      exact div_pos hσsq_pos hn_pos
    have hbenchmark_pos : 0 < nonsaturatedParameterBenchmark b c p q σ n := by
      rw [nonsaturatedParameterBenchmark_apply]
      exact mul_pos hC1_pos (Real.rpow_pos_of_pos hratio_pos (p / (p + q)))
    -- The step remains on the positive branch because both `tN n` and the
    -- benchmark are eventually positive.
    dsimp [hN]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos ht hbenchmark_pos) h_c) (1 / p)
  have h_hN_within :
      Filter.Tendsto hN Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨h_hN_tendsto_zero, h_hN_pos⟩
  have h_nmul_eq :
      ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) * hN n =
          ((((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
            (σ ^ 2) ^ γ) *
            (n : ℝ) ^ δ := by
    filter_upwards [h_hN_eq, Filter.Ici_mem_atTop 1] with n hn_eq hn
    have hn_pos : 0 < (n : ℝ) := by
      exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    -- Multiply the normalized step by `n` and collapse the remaining
    -- sample-size powers to the growing exponent `δ`.
    calc
      (n : ℝ) * hN n
          = (n : ℝ) *
              ((((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
                (σ ^ 2) ^ γ * (n : ℝ) ^ (-γ)) := by
              rw [hn_eq]
      _ =
        ((((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          (σ ^ 2) ^ γ) *
          ((n : ℝ) * (n : ℝ) ^ (-γ)) := by
            ring
      _ =
        ((((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
          (σ ^ 2) ^ γ) *
          (n : ℝ) ^ δ := by
            congr 1
            calc
              (n : ℝ) * (n : ℝ) ^ (-γ)
                  = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-γ) := by
                      rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 - γ) := by
                    have hexp : (1 : ℝ) + -γ = 1 - γ := by ring
                    rw [← Real.rpow_add hn_pos 1 (-γ), hexp]
              _ = (n : ℝ) ^ δ := by
                    have hδ_eq : 1 - γ = δ := by
                      dsimp [γ, δ]
                      field_simp [hpq_ne]
                    rw [hδ_eq]
  have h_pow_tendsto_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop := by
    exact (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  have h_nmul_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * hN n) Filter.atTop Filter.atTop := by
    have h_rhs :
        Filter.Tendsto
          (fun n ↦
            ((((tN n * parameterConstantC1 b c p q) / c) ^ (1 / p)) *
              (σ ^ 2) ^ γ) *
              (n : ℝ) ^ δ)
          Filter.atTop Filter.atTop := by
      exact h_scale_tendsto.pos_mul_atTop h_scale_pos h_pow_tendsto_atTop
    exact h_rhs.congr' (Filter.EventuallyEq.symm h_nmul_eq)
  exact ⟨h_hN_within, h_nmul_tendsto⟩

/-- The saturated parameter benchmark is eventually positive for a pointwise
positive squared source norm, positive `c, σ`, and `p > 1`. -/
lemma saturatedParameterBenchmark_eventually_pos
    (h_c : 0 < c) (h_p : 1 < p) (h_σ : 0 < σ)
    {sourceNormSq : ℕ → ℝ} (h_sourceNormSq_pos : ∀ n, 0 < sourceNormSq n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 <
        saturatedParameterBenchmark c p σ
          (sourceNormSq n) n := by
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := by
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hRatioPos : 0 < (σ ^ 2) / (n : ℝ) := by
    have hSigmaSqPos : 0 < σ ^ 2 := by
      nlinarith [sq_pos_of_pos h_σ]
    exact div_pos hSigmaSqPos hn_pos
  have hC2_pos :
      0 <
        parameterConstantC2 c p
          (sourceNormSq n) := by
    -- The pointwise source-condition norm is the only denominator in `C₂`.
    exact parameterConstantC2_pos (c := c) (p := p) h_c h_p (h_sourceNormSq_pos n)
  -- Expand the source benchmark and prove positivity factor by factor.
  rw [saturatedParameterBenchmark_apply]
  exact mul_pos hC2_pos (Real.rpow_pos_of_pos hRatioPos (p / (3 * p + 1)))

/-- The right-hand side of the critical benchmark root
equation is positive at every positive data size. -/
lemma criticalRootRhs_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_σ : 0 < σ)
    (n : ℕ+) : 0 < criticalRootRhs b c p σ n := by
  have h_p0 : 0 < p := by
    linarith [h_p]
  have hIntegralMain : 0 < KernelMoment.integral p 3 (2 * p) := by
    -- The critical root equation uses the same positive `j = 3`, `s = 2 * p` moment.
    exact
      KernelMoment.integral_pos_three h_p0
        (by nlinarith [h_p]) (by nlinarith [h_p])
  have hScalePos : 0 < (σ ^ 2) / (n : ℝ) := by
    exact div_pos (by nlinarith [sq_pos_of_pos h_σ]) (show 0 < (n : ℝ) by exact_mod_cast n.2)
  have hRestPos : 0 < b ^ (-1 : ℝ) * c ^ 2 * c ^ (1 / p) * p * KernelMoment.integral p 3 (2 * p) := by
    have hLeftPos : 0 < b ^ (-1 : ℝ) * c ^ 2 := by
      exact mul_pos (Real.rpow_pos_of_pos h_b (-1 : ℝ)) (sq_pos_of_pos h_c)
    have hRightPos : 0 < p * KernelMoment.integral p 3 (2 * p) := by
      exact mul_pos h_p0 hIntegralMain
    simpa [mul_assoc] using mul_pos (mul_pos hLeftPos (Real.rpow_pos_of_pos h_c _)) hRightPos
  -- Every factor in the explicit root-equation right-hand side is positive.
  unfold criticalRootRhs
  simpa [mul_assoc] using mul_pos hScalePos hRestPos

end TikhonovEstimation
