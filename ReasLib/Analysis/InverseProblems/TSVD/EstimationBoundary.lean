/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.RiskIncrement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary comparisons for TSVD estimation risk

Power-law risk increments exclude cutoff zero and every cutoff at least the
sample size from eventually minimizing the expected squared estimation error.
-/

public section

noncomputable section

namespace TsvdEstimation

/-- The power-law TSVD risk increment is nondecreasing at positive cutoffs
when `b, c > 0` and `p, q > 1`. The term `m ↦ m ^ (-q)` is antitone
and the term `m ↦ m ^ p` is monotone. -/
theorem stepExpr_mono
    (b c p q σ : ℝ) (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    {n j₁ j₂ : ℕ} (h1 : 0 < j₁) (h12 : j₁ ≤ j₂) :
    -b * (j₁ : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (j₁ : ℝ) ^ p ≤
      -b * (j₂ : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (j₂ : ℝ) ^ p := by
  have hj1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast h1
  have hj12 : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h12
  -- The decaying part decreases, so its negative increases with the index.
  have hdecay : (j₂ : ℝ) ^ (-q) ≤ (j₁ : ℝ) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hj1 hj12 (by linarith : -q ≤ 0)
  -- The noise part increases with the index.
  have hgrow : (j₁ : ℝ) ^ p ≤ (j₂ : ℝ) ^ p :=
    Real.rpow_le_rpow hj1.le hj12 (by linarith : 0 ≤ p)
  have hcoef : (0 : ℝ) ≤ (σ ^ 2) / (n : ℝ) * (1 / c) := by positivity
  exact add_le_add (mul_le_mul_of_nonpos_left hdecay (neg_nonpos.mpr h_b.le))
    (mul_le_mul_of_nonneg_left hgrow hcoef)

/-- For `b, c, σ > 0` and `p, q > 1`, the power-law TSVD risk increment
at cutoff `m = n` is eventually positive. The noise term grows like
`n ^ (p - 1)` while the decaying signal term stays bounded. -/
theorem stepExpr_diagonal_pos_eventually
    (b c p q σ : ℝ) (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < -b * (n : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (n : ℝ) ^ p := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  -- The noise contribution `(σ² / c) * n ^ (p - 1)` is unbounded.
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp1).comp hcast
  have hscaled :
      Filter.Tendsto (fun n : ℕ ↦ (σ ^ 2 / c) * (n : ℝ) ^ (p - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hpow
  have hbig : ∀ᶠ n : ℕ in Filter.atTop, b < (σ ^ 2 / c) * (n : ℝ) ^ (p - 1) :=
    hscaled.eventually (Filter.eventually_gt_atTop b)
  filter_upwards [hbig, Filter.eventually_ge_atTop (1 : ℕ)] with n hbig_n hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  -- Peel one factor `n` off the power `n ^ p` to match the benchmark rate.
  have hsplit : (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) * (n : ℝ) := by
    simpa using Real.rpow_add_one hnne (p - 1)
  have hpterm :
      ((σ ^ 2) / (n : ℝ)) * (1 / c) * (n : ℝ) ^ p = (σ ^ 2 / c) * (n : ℝ) ^ (p - 1) := by
    rw [hsplit]
    field_simp
  have hqle : (n : ℝ) ^ (-q) ≤ 1 := by
    simpa using
      Real.rpow_le_one_of_one_le_of_nonpos (x := (n : ℝ)) (z := -q)
        (by exact_mod_cast hn1) (by linarith : -q ≤ 0)
  have hbterm : -b ≤ -b * (n : ℝ) ^ (-q) := by nlinarith [h_b]
  rw [hpterm]
  linarith

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
variable (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
variable (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
variable
  (h_noise_modeVariance :
    ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
variable (h_singularDecay :
  ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
variable (h_fourierDecay :
  ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd

/-- If the backward TSVD estimation-risk increment at a positive sample
size `n` is positive, the risk at cutoff `n` is at most the risk at any
cutoff `m ≥ n`. The comparison follows by summing the monotone increments. -/
theorem expectedSqErrorObjective_mono_of_step_pos
    {n : ℕ} (hn : 0 < n)
    (hstep : 0 < -b * (n : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (n : ℝ) ^ p)
    {m : ℕ} (hmn : n ≤ m) :
    expectedSqErrorObjective μ K Rtsvd fTrue η n n ≤
      expectedSqErrorObjective μ K Rtsvd fTrue η n m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
      -- The next step is at least the (positive) step at `n`.
      have hk : 0 < n + k + 1 := by omega
      have hstepn := expectedSqErrorObjective_backwardStep_eq_of_modeVariance
        h_tsvd n fTrue μ η b c p q σ (m := n + k + 1) hk (h_noise_memLp n)
        (h_noise_modeVariance n (n + k + 1 - 1)) (h_singularDecay n) (h_fourierDecay n)
      have hpred : n + k + 1 - 1 = n + k := by omega
      rw [hpred] at hstepn
      have hmono := stepExpr_mono b c p q σ h_b h_c h_p h_q
        (n := n) (j₁ := n) (j₂ := n + k + 1) hn (by omega)
      have hpos :
          0 < -b * ((n + k + 1 : ℕ) : ℝ) ^ (-q) +
            ((σ ^ 2) / (n : ℝ)) * (1 / c) * ((n + k + 1 : ℕ) : ℝ) ^ p :=
        lt_of_lt_of_le hstep hmono
      have hle :
          expectedSqErrorObjective μ K Rtsvd fTrue η n (n + k) ≤
            expectedSqErrorObjective μ K Rtsvd fTrue η n (n + k + 1) := by
        linarith
      calc
        expectedSqErrorObjective μ K Rtsvd fTrue η n n
            ≤ expectedSqErrorObjective μ K Rtsvd fTrue η n (n + k) := ih
        _ ≤ expectedSqErrorObjective μ K Rtsvd fTrue η n (n + k + 1) := hle

/-- Eventually the TSVD estimation risk at cutoff `1` is strictly smaller
than at cutoff `0`, since the backward increment at `1` is
`-b + σ ^ 2 / (n * c)`. -/
theorem expectedSqErrorObjective_one_lt_zero_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      expectedSqErrorObjective μ K Rtsvd fTrue η n 1 <
        expectedSqErrorObjective μ K Rtsvd fTrue η n 0 := by
  have hthr : ∀ᶠ n : ℕ in Filter.atTop, σ ^ 2 / (b * c) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_gt_atTop (σ ^ 2 / (b * c)))
  filter_upwards [hthr] with n hn
  have hthr_pos : (0 : ℝ) < σ ^ 2 / (b * c) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans hthr_pos hn
  have hstep := expectedSqErrorObjective_backwardStep_eq_of_modeVariance
    h_tsvd n fTrue μ η b c p q σ (m := 1) (by norm_num) (h_noise_memLp n)
    (h_noise_modeVariance n (1 - 1)) (h_singularDecay n) (h_fourierDecay n)
  have hsub : (1 : ℕ) - 1 = 0 := by norm_num
  rw [hsub] at hstep
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hstep
  -- The threshold hypothesis makes the remaining scalar step negative.
  have hlt : σ ^ 2 / ((n : ℝ) * c) < b := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * c)]
    have hprod : σ ^ 2 < (n : ℝ) * (b * c) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < b * c)).1 hn
    calc
      σ ^ 2 < (n : ℝ) * (b * c) := hprod
      _ = b * ((n : ℝ) * c) := by ring
  have hval : -b + (σ ^ 2) / (n : ℝ) * (1 / c) < 0 := by
    have heq : (σ ^ 2) / (n : ℝ) * (1 / c) = σ ^ 2 / ((n : ℝ) * c) := by
      field_simp
    rw [heq]
    linarith
  linarith

/-- Eventually the TSVD estimation risk at cutoff `n - 1` is strictly
smaller than at cutoff `n`. -/
theorem expectedSqErrorObjective_pred_lt_self_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      expectedSqErrorObjective μ K Rtsvd fTrue η n (n - 1) <
        expectedSqErrorObjective μ K Rtsvd fTrue η n n := by
  filter_upwards [stepExpr_diagonal_pos_eventually b c p q σ h_b h_c h_p h_q h_σ,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hpos hn1
  have hnpos : 0 < n := hn1
  have hstep := expectedSqErrorObjective_backwardStep_eq_of_modeVariance
    h_tsvd n fTrue μ η b c p q σ (m := n) hnpos (h_noise_memLp n)
    (h_noise_modeVariance n (n - 1)) (h_singularDecay n) (h_fourierDecay n)
  linarith

/-- Every family minimizing the TSVD expected squared estimation error
in the sense of comparison on `admissibleIndexSet n` eventually lies strictly
between `0` and `n`. Cutoff `1` beats cutoff `0`, and cutoff `n - 1`
beats every cutoff at least `n`. -/
theorem expectedSqErrorObjective_minimizer_interior_eventually
    {mE : ℕ → ℕ}
    (hmin :
      ∀ n,
        IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) (mE n)) :
    ∀ᶠ n in Filter.atTop, 0 < mE n ∧ mE n < n := by
  filter_upwards [expectedSqErrorObjective_one_lt_zero_eventually
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd),
    expectedSqErrorObjective_pred_lt_self_eventually
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd),
    stepExpr_diagonal_pos_eventually b c p q σ h_b h_c h_p h_q h_σ,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hone hpred hpos hn1
  have hnpos : 0 < n := hn1
  have hlow : ∀ y ∈ Set.Icc 0 n,
      expectedSqErrorObjective μ K Rtsvd fTrue η n (mE n) ≤
        expectedSqErrorObjective μ K Rtsvd fTrue η n y := by
    have h := hmin n
    rw [isMinOn_iff] at h
    simpa [admissibleIndexSet] using h
  constructor
  · by_contra hnot
    have hzero : mE n = 0 := Nat.eq_zero_of_not_pos hnot
    have hle := hlow 1 ⟨by norm_num, hn1⟩
    rw [hzero] at hle
    linarith
  · by_contra hnot
    have hge : n ≤ mE n := Nat.le_of_not_lt hnot
    have hmono := expectedSqErrorObjective_mono_of_step_pos
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hnpos hpos hge
    have hle := hlow (n - 1) ⟨Nat.zero_le _, by omega⟩
    linarith

end

end TsvdEstimation
