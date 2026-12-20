/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.GcvResidual
public import ReasLib.Analysis.InverseProblems.TSVD.OptimalFamily
public import ReasLib.Analysis.InverseProblems.TSVD.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quotient comparisons for expected TSVD GCV

Clearing the squared denominator gives cutoff comparisons and bounds
GCV minimizers above by the benchmark floor.
-/

public section

open scoped Asymptotics TsvdEstimation.Notation
open TsvdEstimation

namespace TsvdGcv

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A forward one-step GCV comparison can be
rearranged into the exact successor-residual inequality that survives
denominator clearing. -/
lemma successorResidualControl_of_forwardComparison
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm_succ_lt : m + 1 < n)
    (h_compare :
      TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m ≤
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n (m + 1)) :
    let gap : ℝ := ((n - (m + 1) : ℕ) : ℝ)
    gap ^ 2 *
        ((n : ℝ) * b * c * (((m + 1 : ℕ) : ℝ) ^ (-(p + q))) + σ ^ 2) ≤
      (2 * gap + 1) *
        ((n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n (m + 1)) := by
  have hm_lt : m < n := lt_trans (Nat.lt_succ_self m) hm_succ_lt
  have hn_pos_nat : 0 < n := lt_trans (Nat.succ_pos _) hm_succ_lt
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hgap_pos_nat : 0 < n - (m + 1) := Nat.sub_pos_of_lt hm_succ_lt
  have hgap_pos : 0 < (((n - (m + 1) : ℕ) : ℝ)) := by
    exact_mod_cast hgap_pos_nat
  have hcompare_gap :
      (((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m) /
          ((((n - (m + 1) : ℕ) : ℝ) + 1) ^ 2) ≤
        (((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n (m + 1)) /
          (((n - (m + 1) : ℕ) : ℝ) ^ 2) := by
    have hcurr_gap :
        (((n - m : ℕ) : ℝ)) = (((n - (m + 1) : ℕ) : ℝ) + 1) := by
      have hnat : n - m = n - (m + 1) + 1 := by
        omega
      exact_mod_cast hnat
    -- Rewrite both objectives into the stable residual-over-gap quotient form.
    rw [expectedObjective_eq_gapResidualQuotient
      (μ := μ) (K := K) (Rtsvd := Rtsvd) (fTrue := fTrue) (η := η) (hm_lt := hm_lt),
      expectedObjective_eq_gapResidualQuotient
        (μ := μ) (K := K) (Rtsvd := Rtsvd) (fTrue := fTrue) (η := η) (hm_lt := hm_succ_lt)]
      at h_compare
    simpa [hcurr_gap] using h_compare
  have hstep :
      expectedResidualObjective μ K Rtsvd fTrue η n m =
        expectedResidualObjective μ K Rtsvd fTrue η n (m + 1) +
          (b * c * (((m + 1 : ℕ) : ℝ) ^ (-(p + q))) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
    -- Rewrite the predecessor residual through the exact successor decrement.
    have hback :=
      expectedResidualObjective_backwardStep_eq
        (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
        (Rtsvd := Rtsvd) (n := n) (m := m + 1)
        (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
        (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
        (h_noise_modeVariance := h_noise_modeVariance)
        (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
        (h_tsvd := h_tsvd) (hm := Nat.succ_pos _)
    have hpred : m + 1 - 1 = m := by omega
    have hback' :
        expectedResidualObjective μ K Rtsvd fTrue η n (m + 1) -
            expectedResidualObjective μ K Rtsvd fTrue η n m =
          -(b * c * (((m + 1 : ℕ) : ℝ) ^ (-(p + q))) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
      simpa [hpred] using hback
    linarith
  let gap : ℝ := ((n - (m + 1) : ℕ) : ℝ)
  have hcompare_cleared :
      gap ^ 2 *
          (((n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n (m + 1)) +
            ((n : ℝ) * b * c * (((m + 1 : ℕ) : ℝ) ^ (-(p + q))) + σ ^ 2)) ≤
        (gap + 1) ^ 2 *
          ((n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n (m + 1)) := by
    dsimp [gap]
    rw [hstep] at hcompare_gap
    have htmp := hcompare_gap
    field_simp [hn_pos.ne', hgap_pos.ne'] at htmp
    simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using htmp
  -- Expand the cleared comparison and isolate the exact residual control.
  dsimp [gap]
  nlinarith [hcompare_cleared]

/-- A backward GCV comparison at a positive admissible cutoff makes the scalar
bias–variance step expression nonpositive under the TSVD moment and decay laws. -/
private lemma stepExpr_nonpos_of_backwardComparison
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm_pos : 0 < m)
    (hm_lt : m < n)
    (h_compare :
      TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m ≤
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n (m - 1)) :
    -b * (m : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p ≤ 0 := by
  have hn_pos_nat : 0 < n := lt_trans hm_pos hm_lt
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hgap_pos_nat : 0 < n - m := Nat.sub_pos_of_lt hm_lt
  have hgap_pos : 0 < (((n - m : ℕ) : ℝ)) := by
    exact_mod_cast hgap_pos_nat
  have hm_prev_lt : m - 1 < n := lt_of_le_of_lt (Nat.sub_le _ _) hm_lt
  have hcompare_gap :
      (((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m) /
          (((n - m : ℕ) : ℝ) ^ 2) ≤
        (((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n (m - 1)) /
          ((((n - m : ℕ) : ℝ) + 1) ^ 2) := by
    have hprev_gap :
        (((n - (m - 1) : ℕ) : ℝ)) = (((n - m : ℕ) : ℝ) + 1) := by
      have hnat : n - (m - 1) = n - m + 1 := by
        omega
      exact_mod_cast hnat
    rw [expectedObjective_eq_gapResidualQuotient
      (μ := μ) (K := K) (Rtsvd := Rtsvd) (fTrue := fTrue) (η := η) (hm_lt := hm_lt),
      expectedObjective_eq_gapResidualQuotient
        (μ := μ) (K := K) (Rtsvd := Rtsvd) (fTrue := fTrue) (η := η) (hm_lt := hm_prev_lt)]
      at h_compare
    simpa [hprev_gap] using h_compare
  have hstep :
      expectedResidualObjective μ K Rtsvd fTrue η n (m - 1) =
        expectedResidualObjective μ K Rtsvd fTrue η n m +
          (b * c * (m : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
    have hback :=
      expectedResidualObjective_backwardStep_eq
        (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
        (Rtsvd := Rtsvd) (n := n) (m := m)
        (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
        (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
        (h_noise_modeVariance := h_noise_modeVariance)
        (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
        (h_tsvd := h_tsvd) hm_pos
    linarith
  have hnoise_lb :
      (((n - m : ℕ) : ℝ) * (σ ^ 2)) / (n : ℝ) ^ 2 ≤
        expectedResidualObjective μ K Rtsvd fTrue η n m :=
    expectedResidualObjective_noiseWindow_lowerBound
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (m := m)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hm_lt
  let gap : ℝ := ((n - m : ℕ) : ℝ)
  have hcompare_cleared :
      (n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n m * (gap + 1) ^ 2 ≤
        gap ^ 2 *
          ((n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n m +
            ((n : ℝ) * b * c * (m : ℝ) ^ (-(p + q)) + σ ^ 2)) := by
    dsimp [gap]
    rw [hstep] at hcompare_gap
    have htmp := hcompare_gap
    field_simp [hn_pos.ne', hgap_pos.ne'] at htmp
    simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using htmp
  have hlin :
      (2 * gap + 1) * ((n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n m) ≤
        gap ^ 2 * ((n : ℝ) * b * c * (m : ℝ) ^ (-(p + q)) + σ ^ 2) := by
    nlinarith [hcompare_cleared]
  have hnoise_cleared :
      gap * (σ ^ 2) ≤ (n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n m := by
    have hmul :=
      mul_le_mul_of_nonneg_right hnoise_lb (show 0 ≤ (n : ℝ) ^ 2 by positivity)
    have htmp := hmul
    field_simp [hn_pos.ne'] at htmp
    nlinarith [htmp]
  have hlineq :
      (gap + 1) * (σ ^ 2) ≤ gap * ((n : ℝ) * b * c * (m : ℝ) ^ (-(p + q))) := by
    nlinarith [hlin, hnoise_cleared]
  have hsignal_ge :
      σ ^ 2 ≤ (n : ℝ) * b * c * (m : ℝ) ^ (-(p + q)) := by
    have hσ_nonneg : 0 ≤ σ ^ 2 := by positivity
    have hgap_scaled :
        gap * (σ ^ 2) ≤ gap * ((n : ℝ) * b * c * (m : ℝ) ^ (-(p + q))) := by
      calc
        gap * (σ ^ 2) ≤ (gap + 1) * (σ ^ 2) := by
          nlinarith [hgap_pos, hσ_nonneg]
        _ ≤ gap * ((n : ℝ) * b * c * (m : ℝ) ^ (-(p + q))) := hlineq
    nlinarith [hgap_scaled, hgap_pos]
  have hm_real_pos : 0 < (m : ℝ) := by
    exact_mod_cast hm_pos
  have hm_factor :
      (m : ℝ) ^ (-(p + q)) * (m : ℝ) ^ p = (m : ℝ) ^ (-q) := by
    rw [← Real.rpow_add hm_real_pos]
    congr 2
    ring
  have hstep_bound :
      ((σ ^ 2) / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p ≤ b * (m : ℝ) ^ (-q) := by
    let scale : ℝ := (1 / c) * (m : ℝ) ^ p / (n : ℝ)
    have hscale_nonneg : 0 ≤ scale := by
      positivity
    have hscaled := mul_le_mul_of_nonneg_right hsignal_ge hscale_nonneg
    calc
      ((σ ^ 2) / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p
          = (σ ^ 2) * scale := by
              dsimp [scale]
              field_simp [hn_pos.ne']
      _ ≤ ((n : ℝ) * b * c * (m : ℝ) ^ (-(p + q))) * scale := hscaled
      _ = b * ((m : ℝ) ^ (-(p + q)) * (m : ℝ) ^ p) := by
            dsimp [scale]
            field_simp [hn_pos.ne', h_c.ne']
      _ = b * (m : ℝ) ^ (-q) := by rw [hm_factor]
  linarith

/-- Under the TSVD moment and decay laws, a backward comparison at a positive
admissible cutoff bounds that cutoff above by the real balance threshold. -/
lemma le_benchmark_of_backwardComparison
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm_pos : 0 < m)
    (hm_lt : m < n)
    (h_compare :
      TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m ≤
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n (m - 1)) :
    (m : ℝ) ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := by
  have hn_pos : 0 < n := lt_trans hm_pos hm_lt
  have h_step :
      -b * (m : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p ≤ 0 :=
    stepExpr_nonpos_of_backwardComparison
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (m := m)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hm_pos hm_lt h_compare
  have hpq : 0 < p + q := by linarith
  exact le_benchmark_of_stepExpr_nonpos h_b h_c hpq h_σ
    (by exact_mod_cast hm_pos) hn_pos h_step

/-- A GCV minimizer at a sample size where the benchmark is GCV-admissible
lies at or below the benchmark floor under the TSVD moment and decay laws. -/
lemma minimizer_le_optimalIndex
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n mStar : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hmStar_mem : mStar ∈ TsvdGcv.gcvAdmissibleIndexSet n)
    (h_min :
      IsMinOn
        (TsvdGcv.expectedObjective μ K Rtsvd fTrue η n)
        (TsvdGcv.gcvAdmissibleIndexSet n)
        mStar)
    (h_optimalIndex_mem :
      optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    mStar ≤ optimalIndex b c p q σ n := by
  have hmStar_lt : mStar < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n mStar).1 hmStar_mem |>.2
  have hmin_compare :
      ∀ y ∈ TsvdGcv.gcvAdmissibleIndexSet n,
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n mStar ≤
          TsvdGcv.expectedObjective μ K Rtsvd fTrue η n y := by
    -- Unpack the `IsMinOn` witness into the pointwise comparison form used by
    -- the predecessor and successor bridge lemmas.
    simpa [isMinOn_iff] using h_min
  by_cases hm_pos : 0 < mStar
  · have hprofile_eq :
        (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) =
          ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
      -- Normalize the benchmark expression to the explicit floor profile.
      calc
        (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q))))
            = (1 / (b * c) : ℝ) ^ (-(1 / (p + q))) *
                (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
                  rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = (((1 / (b * c) : ℝ)⁻¹) ^ (1 / (p + q))) *
              (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
                rw [Real.rpow_neg_eq_inv_rpow]
        _ = ((b * c) ^ (1 / (p + q))) *
              (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
                rw [one_div, inv_inv]
    have hprofile_nonneg :
        0 ≤ ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
      positivity
    have hmPred_mem : mStar - 1 ∈ TsvdGcv.gcvAdmissibleIndexSet n := by
      -- Positive minimizers allow the predecessor comparison on the same
      -- denominator-valid admissible set.
      rw [TsvdGcv.mem_gcvAdmissibleIndexSet_iff]
      refine ⟨⟨Nat.zero_le _, le_trans (Nat.sub_le _ _) (Nat.le_of_lt hmStar_lt)⟩, ?_⟩
      exact lt_of_le_of_lt (Nat.sub_le _ _) hmStar_lt
    have hbenchmark :
        (mStar : ℝ) ≤
          (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) :=
      le_benchmark_of_backwardComparison
        (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
        (Rtsvd := Rtsvd) (n := n) (m := mStar)
        (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
        (h_noise_memLp := h_noise_memLp)
        (h_noise_meanZero := h_noise_meanZero)
        (h_noise_modeVariance := h_noise_modeVariance)
        (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
        (h_tsvd := h_tsvd) hm_pos hmStar_lt (hmin_compare (mStar - 1) hmPred_mem)
    have hreal :
        (mStar : ℝ) ≤
          ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
      calc
        (mStar : ℝ)
            ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := hbenchmark
        _ = ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := hprofile_eq
    -- Convert the real upper bound to the defining floor inequality.
    rw [optimalIndex_def]
    exact (Nat.le_floor_iff hprofile_nonneg).2 hreal
  · have hm_zero : mStar = 0 := by
      exact Nat.eq_zero_of_le_zero (le_of_not_gt hm_pos)
    -- The boundary case `mStar = 0` is already below every admissible nat benchmark.
    simp [hm_zero]

/-- Under the TSVD moment and decay laws and eventual admissibility of the
benchmark, an eventually GCV-optimal family is eventually at most the benchmark. -/
lemma IsOptimalFamilyEventually.eventually_le_optimalIndex
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mV : ℕ → ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_gcvOptimal : TsvdGcv.IsOptimalFamilyEventually μ K Rtsvd fTrue η mV)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop, mV n ≤ optimalIndex b c p q σ n := by
  have h_mem :
      ∀ᶠ n in Filter.atTop, mV n ∈ TsvdGcv.gcvAdmissibleIndexSet n :=
    TsvdGcv.IsOptimalFamilyEventually.eventually_mem h_gcvOptimal
  have h_min :
      ∀ᶠ n in Filter.atTop,
        IsMinOn
          (TsvdGcv.expectedObjective μ K Rtsvd fTrue η n)
          (TsvdGcv.gcvAdmissibleIndexSet n)
          (mV n) :=
    TsvdGcv.IsOptimalFamilyEventually.eventually_isMinOn h_gcvOptimal
  -- Push the pointwise backward-comparison theorem through the eventual
  -- admissibility and minimizer witnesses carried by `h_gcvOptimal`.
  filter_upwards [h_mem, h_min, h_optimalIndex_mem] with n hn_mem hn_min hn_optimal
  exact
    minimizer_le_optimalIndex
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (mStar := mV n)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hn_mem hn_min hn_optimal

/-- For positive `a` and `d`, a noise lower bound `σ² ≤ a * eβ` implies that
`(2 * a + d) * eβ` is at least `2 * σ²`. -/
private lemma benchmarkObjectiveUpperImpossible_of_noiseWindow
    {a d σ eβ : ℝ}
    (ha : 0 < a)
    (hd : 0 < d)
    (hnoise : σ ^ 2 ≤ a * eβ) :
    ¬ ((2 * a + d) * eβ < 2 * σ ^ 2) := by
  -- The benchmark noise floor gives `a * eβ ≥ σ²`; multiplying it by the
  -- strictly larger factor `2 + d / a` rules out the stronger upper bound.
  have heβ_nonneg : 0 ≤ eβ := by
    nlinarith
  have hge :
      2 * σ ^ 2 ≤ (2 * a + d) * eβ := by
    nlinarith
  exact not_lt_of_ge hge

/-- A buffered residual upper envelope and a small
step-to-gap ratio are enough to turn a cleared residual-gap inequality into a
strict GCV quotient comparison. -/
lemma strictComparison_of_gapResidualBounds
    {resk resm gapk d gain C θ σ : ℝ}
    (hσ_pos : 0 < σ)
    (hd_pos : 0 < d)
    (hgapk_pos : 0 < gapk)
    (hresk_nonneg : 0 ≤ resk)
    (hθ_nonneg : 0 ≤ θ)
    (h_upper : resk ≤ C * gapk * σ ^ 2)
    (h_gap : gain * d * σ ^ 2 + resk ≤ resm)
    (h_stepRatio : d ≤ θ * gapk)
    (h_coeff : C * (2 + θ) < gain) :
    resk / gapk ^ 2 < resm / (gapk + d) ^ 2 := by
  have hratio_bound : 2 * gapk + d ≤ (2 + θ) * gapk := by
    -- The short comparison window is controlled by the denominator gap through
    -- the explicit ratio parameter `θ`.
    nlinarith
  have hC_nonneg : 0 ≤ C := by
    -- The upper envelope can only hold with a nonnegative coefficient because
    -- both the residual numerator and the noise-window scale are nonnegative.
    by_contra hC_neg
    have hscale_pos : 0 < gapk * σ ^ 2 := by positivity
    nlinarith [h_upper, hresk_nonneg, hscale_pos]
  have hresk_mul :
      resk * (2 * gapk + d) ≤ C * gapk * σ ^ 2 * ((2 + θ) * gapk) := by
    have h1 : resk * (2 * gapk + d) ≤ (C * gapk * σ ^ 2) * (2 * gapk + d) := by
      gcongr
    have h2 :
        (C * gapk * σ ^ 2) * (2 * gapk + d) ≤
          (C * gapk * σ ^ 2) * ((2 + θ) * gapk) := by
      gcongr
    exact le_trans h1 h2
  have hσsq_gap_pos : 0 < σ ^ 2 * gapk ^ 2 := by positivity
  have hcoeff_scaled :
      C * (2 + θ) * (σ ^ 2 * gapk ^ 2) < gain * (σ ^ 2 * gapk ^ 2) := by
    exact mul_lt_mul_of_pos_right h_coeff hσsq_gap_pos
  have hstrict_core :
      resk * (2 * gapk + d) < gain * σ ^ 2 * gapk ^ 2 := by
    have htmp : resk * (2 * gapk + d) ≤ C * (2 + θ) * (σ ^ 2 * gapk ^ 2) := by
      nlinarith [hresk_mul]
    exact lt_of_le_of_lt htmp <| by
      nlinarith [hcoeff_scaled]
  have hstrict_term :
      resk * (d * (2 * gapk + d)) < gain * d * σ ^ 2 * gapk ^ 2 := by
    -- Multiply the one-step strict gain by the positive comparison-window
    -- length `d`.
    have := mul_lt_mul_of_pos_left hstrict_core hd_pos
    nlinarith
  have hgap_scaled :
      gain * d * σ ^ 2 * gapk ^ 2 + resk * gapk ^ 2 ≤ resm * gapk ^ 2 := by
    -- Clear the common denominator `gapk²` on the residual-gap inequality.
    have hmul := mul_le_mul_of_nonneg_right h_gap (show 0 ≤ gapk ^ 2 by positivity)
    nlinarith
  have hnum : resk * (gapk + d) ^ 2 < resm * gapk ^ 2 := by
    have hlt :
        resk * gapk ^ 2 + resk * (d * (2 * gapk + d)) <
          resk * gapk ^ 2 + gain * d * σ ^ 2 * gapk ^ 2 := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_lt_add_left hstrict_term (resk * gapk ^ 2)
    have hle :
        resk * gapk ^ 2 + gain * d * σ ^ 2 * gapk ^ 2 ≤ resm * gapk ^ 2 := by
      nlinarith [hgap_scaled]
    have hcombine := lt_of_lt_of_le hlt hle
    have hexpand :
        resk * (gapk + d) ^ 2 =
          resk * gapk ^ 2 + resk * (d * (2 * gapk + d)) := by
      ring
    rw [hexpand]
    exact hcombine
  have hgoal : resk / gapk ^ 2 < resm / (gapk + d) ^ 2 := by
    -- A final denominator clearing turns the numerator comparison into the
    -- desired strict quotient comparison.
    field_simp [pow_two, hgapk_pos.ne', (show gapk + d ≠ 0 by linarith)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hnum
  exact hgoal

/-- Sublinear growth of the benchmark places it
inside the denominator-valid GCV admissible set, independently of estimation
optimality and the integer tie case. -/
lemma optimalIndex_eventually_mem_gcvAdmissible
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n := by
  -- The benchmark is sublinear in the data size, independently of a
  -- particular estimation minimizer or the integer tie case.
  filter_upwards [eventually_two_mul_optimalIndex_lt b c p q σ
    h_b h_c h_p h_q h_σ] with n hn
  have hlt : optimalIndex b c p q σ n < n := by omega
  rw [TsvdGcv.mem_gcvAdmissibleIndexSet_iff]
  exact ⟨⟨Nat.zero_le _, hlt.le⟩, hlt⟩

end

end TsvdGcv
