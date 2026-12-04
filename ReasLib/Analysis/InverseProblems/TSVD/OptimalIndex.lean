/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
public import ReasLib.Analysis.InverseProblems.TSVD.RiskIncrement
public import ReasLib.Order.Minimizer.FiniteDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on an optimal TSVD truncation index

Under exact power laws for the squared singular values and squared signal
coefficients, and the stated noise moment assumptions, an interior
minimizer of the expected squared estimation error has a nonpositive
backward difference and a nonnegative forward difference. The balance
point at which the risk increment vanishes lies between the minimizing
index and its successor. Taking the natural floor gives the corresponding
two adjacent candidate indices.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

section

variable {b c p q σ : ℝ} {n : ℕ}

/-- For positive scale parameters and positive sample size, a nonpositive
power-law risk increment puts the cutoff below the real balance point. -/
private theorem stepExpr_nonpos_implies_benchmarkUpper
    (h_b : 0 < b) (h_c : 0 < c) (h_pq : 0 < p + q) (h_σ : 0 < σ)
    {x : ℝ} (hx_pos : 0 < x) (hn_pos : 0 < n)
    (h_step :
      -b * x ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p ≤ 0) :
    x ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := by
  have hx_nonneg : 0 ≤ x := le_of_lt hx_pos
  have hstep_mul :
      (((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p) * x ^ q ≤
        (b * x ^ (-q)) * x ^ q := by
    -- Multiply the step inequality by the positive factor `x ^ q`.
    have hmain :
        ((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p ≤ b * x ^ (-q) := by
      linarith
    exact mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hx_nonneg q)
  have hpow_le :
      x ^ (p + q) ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) := by
    have haux :
        (((σ ^ 2) / (n : ℝ)) * (1 / c)) * x ^ (p + q) ≤ b := by
      calc
        (((σ ^ 2) / (n : ℝ)) * (1 / c)) * x ^ (p + q)
            = ((((σ ^ 2) / (n : ℝ)) * (1 / c)) * x ^ p) * x ^ q := by
                rw [Real.rpow_add hx_pos]
                ring_nf
        _ ≤ (b * x ^ (-q)) * x ^ q := hstep_mul
        _ = b * (x ^ (-q) * x ^ q) := by rw [mul_assoc]
        _ = b * x ^ (0 : ℝ) := by
              simp only [← Real.rpow_add hx_pos, neg_add_cancel]
        _ = b := by simp
    have hdiv :
        x ^ (p + q) ≤ b / (((σ ^ 2) / (n : ℝ)) * (1 / c)) := by
      exact (le_div_iff₀ (show 0 < ((σ ^ 2) / (n : ℝ)) * (1 / c) by positivity)).2 <|
        by simpa [mul_comm, mul_left_comm, mul_assoc] using haux
    calc
      x ^ (p + q) ≤ b / (((σ ^ 2) / (n : ℝ)) * (1 / c)) := hdiv
      _ = (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) := by
            field_simp [h_b.ne', h_c.ne', h_σ.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast hn_pos.ne')]
  have hroot :
      x ≤ ((((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) ^ ((p + q)⁻¹)) := by
    -- Take the positive `(p + q)`-th root of the power inequality.
    simpa [one_div] using
      (Real.le_rpow_inv_iff_of_pos
        (show 0 ≤ x by exact hx_nonneg)
        (show 0 ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) by positivity)
        h_pq).2 hpow_le
  simpa [one_div, Real.rpow_neg_eq_inv_rpow] using hroot

/-- For positive scale parameters and positive sample size, a nonnegative
power-law risk increment puts the cutoff above the real balance point. -/
private theorem stepExpr_nonneg_implies_benchmarkLower
    (h_b : 0 < b) (h_c : 0 < c) (h_pq : 0 < p + q) (h_σ : 0 < σ)
    {x : ℝ} (hx_pos : 0 < x) (hn_pos : 0 < n)
    (h_step :
      0 ≤ -b * x ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p) :
    (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤ x := by
  have hx_nonneg : 0 ≤ x := le_of_lt hx_pos
  have hstep_mul :
      (b * x ^ (-q)) * x ^ q ≤
        (((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p) * x ^ q := by
    -- Multiply the reversed step inequality by the positive factor `x ^ q`.
    have hmain :
        b * x ^ (-q) ≤ ((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p := by
      linarith
    exact mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hx_nonneg q)
  have hpow_le :
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) ≤ x ^ (p + q) := by
    have haux :
        b ≤ (((σ ^ 2) / (n : ℝ)) * (1 / c)) * x ^ (p + q) := by
      calc
        b = b * x ^ (0 : ℝ) := by simp
        _ = b * (x ^ (-q) * x ^ q) := by
              simp only [← Real.rpow_add hx_pos, neg_add_cancel]
        _ = (b * x ^ (-q)) * x ^ q := by rw [mul_assoc]
        _ ≤ (((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p) * x ^ q := hstep_mul
        _ = (((σ ^ 2) / (n : ℝ)) * (1 / c)) * x ^ (p + q) := by
              rw [Real.rpow_add hx_pos]
              ring_nf
    have hdiv :
        b / (((σ ^ 2) / (n : ℝ)) * (1 / c)) ≤ x ^ (p + q) := by
      exact (div_le_iff₀ (show 0 < ((σ ^ 2) / (n : ℝ)) * (1 / c) by positivity)).2 <|
        by simpa [mul_comm, mul_left_comm, mul_assoc] using haux
    calc
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹)
          = b / (((σ ^ 2) / (n : ℝ)) * (1 / c)) := by
              field_simp [h_b.ne', h_c.ne', h_σ.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast hn_pos.ne')]
      _ ≤ x ^ (p + q) := hdiv
  have hroot :
      ((((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) ^ ((p + q)⁻¹)) ≤ x := by
    -- Convert the power inequality back to a bound on `x`.
    simpa [one_div] using
      (Real.rpow_inv_le_iff_of_pos
        (show 0 ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ)))⁻¹) by positivity)
        (show 0 ≤ x by exact hx_nonneg)
        h_pq).2 hpow_le
  simpa [one_div, Real.rpow_neg_eq_inv_rpow] using hroot

end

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
variable (n mStar : ℕ)
variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
variable (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
variable (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
variable
  (h_noise_modeVariance :
    ∀ k i,
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
variable
  (h_singularDecay :
    ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
variable
  (h_fourierDecay :
    ∀ k, (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
variable
  (h_min :
    IsMinOn
      (expectedSqErrorObjective μ K Rtsvd fTrue η n)
      (admissibleIndexSet n)
      mStar)
  (hm_pos : 0 < mStar)
  (hm_lt : mStar < n)

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd h_min hm_pos hm_lt

/-- At a positive interior minimizer of the TSVD risk on `admissibleIndexSet n`,
the backward difference equals the power-law increment at that cutoff and
is nonpositive under the exact square-decay and noise moment laws. -/
theorem backwardDiffNonpos :
    expectedSqErrorObjective μ K Rtsvd fTrue η n mStar -
        expectedSqErrorObjective μ K Rtsvd fTrue η n (mStar - 1) =
      -b * (mStar : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (mStar : ℝ) ^ p ∧
        -b * (mStar : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (mStar : ℝ) ^ p ≤ 0 := by
  have hStep := expectedSqErrorObjective_backwardStep_eq h_tsvd n fTrue μ η b c p q σ
    hm_pos (h_noise_memLp n) (h_noise_modeVariance n (mStar - 1))
    (h_singularDecay n) (h_fourierDecay n)
  exact ⟨hStep, hStep ▸ IsMinOn.backwardDiff_nonpos
    (expectedSqErrorObjective μ K Rtsvd fTrue η n) n mStar h_min hm_lt⟩

/-- At a positive interior minimizer of the TSVD risk on `admissibleIndexSet n`,
the forward difference equals the power-law increment at the successor
cutoff and is nonnegative under the exact square-decay and noise moment laws. -/
theorem forwardDiffNonneg :
    fwdDiff 1 (expectedSqErrorObjective μ K Rtsvd fTrue η n) mStar =
      -b * ((mStar + 1 : ℕ) : ℝ) ^ (-q) +
        ((σ ^ 2) / (n : ℝ)) * (1 / c) * ((mStar + 1 : ℕ) : ℝ) ^ p ∧
        0 ≤
          -b * ((mStar + 1 : ℕ) : ℝ) ^ (-q) +
            ((σ ^ 2) / (n : ℝ)) * (1 / c) * ((mStar + 1 : ℕ) : ℝ) ^ p := by
  have hStep := expectedSqErrorObjective_forwardStep_eq h_tsvd n fTrue μ η b c p q σ
    mStar (h_noise_memLp n) (h_noise_modeVariance n mStar)
    (h_singularDecay n) (h_fourierDecay n)
  exact ⟨hStep, hStep ▸ IsMinOn.fwdDiff_nonneg
    (expectedSqErrorObjective μ K Rtsvd fTrue η n) n mStar h_min hm_lt⟩

/-- Under the power-law signal and singular-value profiles and the noise
moment law, the real balance point minus one bounds the interior TSVD
risk minimizer from below. -/
theorem optimalIndexLowerBound :
    -1 +
        (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤
      (mStar : ℝ) := by
  have hn_pos : 0 < n := lt_trans hm_pos hm_lt
  have h_forward := (forwardDiffNonneg
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
    (Rtsvd := Rtsvd) (n := n) (mStar := mStar)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := h_noise_modeVariance)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_min := h_min) (hm_pos := hm_pos) (hm_lt := hm_lt)).2
  have hbenchmark :
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤
        (((mStar + 1 : ℕ) : ℝ)) := by
    -- Apply the scalar lower benchmark to the successor forward step.
    exact stepExpr_nonneg_implies_benchmarkLower
      h_b h_c (by linarith) h_σ
      (x := ((mStar + 1 : ℕ) : ℝ)) (hx_pos := by positivity) (hn_pos := hn_pos)
      (h_step := h_forward)
  -- Subtract the successor `1` from the real bound.
  have hsucc : (((mStar + 1 : ℕ) : ℝ)) = (mStar : ℝ) + 1 := by
    norm_num
  linarith [hbenchmark, hsucc]

/-- Under the power-law signal and singular-value profiles and the noise
moment law, the real balance point bounds the interior TSVD risk
minimizer from above. -/
theorem optimalIndexUpperBound :
    (mStar : ℝ) ≤
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := by
  have hn_pos : 0 < n := lt_trans hm_pos hm_lt
  have h_backward := (backwardDiffNonpos
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
    (Rtsvd := Rtsvd) (n := n) (mStar := mStar)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := h_noise_modeVariance)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_min := h_min) (hm_pos := hm_pos) (hm_lt := hm_lt)).2
  -- Apply the scalar upper benchmark to the backward step at `mStar`.
  exact stepExpr_nonpos_implies_benchmarkUpper
      h_b h_c (by linarith) h_σ
    (x := mStar) (hx_pos := by exact_mod_cast hm_pos) (hn_pos := hn_pos)
    (h_step := h_backward)

/-- Under the exact TSVD power-law and noise moment assumptions, the interior
risk minimizer lies between the floor of the real benchmark minus one
and the floor itself, with subtraction in the natural numbers. -/
theorem interiorMinimizer_le_optimalIndex_bounds :
    optimalIndex b c p q σ n - 1 ≤ mStar ∧ mStar ≤ optimalIndex b c p q σ n := by
  have hprofile_eq :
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
  constructor
  · have hreal :
        ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) ≤
          (mStar : ℝ) + 1 := by
      have hlow :
          -1 + (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤ (mStar : ℝ) :=
        optimalIndexLowerBound
          (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
          (Rtsvd := Rtsvd) (n := n) (mStar := mStar)
          (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
          (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
          (h_noise_modeVariance := h_noise_modeVariance)
          (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
          (h_tsvd := h_tsvd) (h_min := h_min) (hm_pos := hm_pos) (hm_lt := hm_lt)
      have hq :
          (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤ (mStar : ℝ) + 1 := by
        linarith
      calc
        ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))
            = (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := by
                symm
                exact hprofile_eq
        _ ≤ (mStar : ℝ) + 1 := hq
    have hrealNat :
        ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) ≤
          (((mStar + 1 : ℕ) : ℝ)) := by
      simpa using hreal
    have hfloor_le :
        optimalIndex b c p q σ n ≤ mStar + 1 := by
      rw [optimalIndex_def]
      exact Nat.floor_le_of_le hrealNat
    -- Convert the successor bound to the claimed one-step neighborhood.
    exact (Nat.sub_le_iff_le_add).2 <| by simpa [Nat.add_comm] using hfloor_le
  · have hreal :
        (mStar : ℝ) ≤
          ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
      have hupp :
          (mStar : ℝ) ≤
            (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) :=
        optimalIndexUpperBound
          (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
          (Rtsvd := Rtsvd) (n := n) (mStar := mStar)
          (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
          (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
          (h_noise_modeVariance := h_noise_modeVariance)
          (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
          (h_tsvd := h_tsvd) (h_min := h_min) (hm_pos := hm_pos) (hm_lt := hm_lt)
      calc
        (mStar : ℝ)
            ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := hupp
        _ = ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := hprofile_eq
    -- The upper real bound places `mStar` below the defining floor.
    rw [optimalIndex_def]
    exact (Nat.le_floor_iff hprofile_nonneg).2 hreal

end TsvdEstimation
