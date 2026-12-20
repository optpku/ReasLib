/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ErrorBenchmark
public import ReasLib.Analysis.InverseProblems.TSVD.TruncationIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-law benchmarks for truncated singular value decomposition

The estimation benchmark floors a real power-law profile to obtain a
truncation index. The module gives the filter threshold associated with
that integer index, the power-law benchmark for the threshold, and the
constant in the expected squared estimation-error benchmark. The sign
of a power-law increment bounds the cutoff by the real balance point. The
discrepancy principle has a separate real index benchmark with the same
exponent on the noise variance divided by sample size and a different
coefficient.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TsvdEstimation

/-- The real-valued profile whose floor defines the TSVD optimal truncation
index. -/
@[expose] def optimalIndexProfile (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))

/-- The defining pointwise formula for `optimalIndexProfile`. -/
theorem optimalIndexProfile_def (b c p q σ : ℝ) (n : ℕ) :
    optimalIndexProfile b c p q σ n =
      ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
  rfl

/-- The scalar coefficient in the TSVD filter-parameter power-law benchmark,
given by raising the ratio `c ^ q / b ^ p` to the power `1 / (p + q)`. -/
@[expose] def parameterConstant (b c p q : ℝ) : ℝ :=
  (c ^ q / b ^ p) ^ (1 / (p + q))

/-- The defining closed form for the TSVD filter-parameter benchmark coefficient. -/
theorem parameterConstant_def (b c p q : ℝ) :
    parameterConstant b c p q = (c ^ q / b ^ p) ^ (1 / (p + q)) := by
  rfl

/-- The TSVD filter-parameter benchmark scales the ratio of squared noise scale to sample
size, raised to the power `p / (p + q)`, by the coefficient `parameterConstant b c p q`. -/
@[expose] def parameterBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ parameterConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))

/-- The defining pointwise power-law formula for the TSVD filter-parameter benchmark. -/
theorem parameterBenchmark_def (b c p q σ : ℝ) (n : ℕ) :
    parameterBenchmark b c p q σ n =
      parameterConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) := by
  rfl

/-- The TSVD filter threshold at each sample size is `c` times the natural-valued
truncation index cast to the reals and raised to the power `-p`. -/
@[expose] def optimalFilterParameter (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ c * ((TsvdEstimation.optimalIndex b c p q σ n : ℝ) ^ (-p))

/-- The defining pointwise formula for the TSVD filter threshold in terms of the
natural-valued truncation index. -/
theorem optimalFilterParameter_def (b c p q σ : ℝ) (n : ℕ) :
    optimalFilterParameter b c p q σ n =
      c * ((TsvdEstimation.optimalIndex b c p q σ n : ℝ) ^ (-p)) := by
  rfl

section

variable {b c p q σ : ℝ} {n : ℕ}

/-- For positive cutoff, sample size, scales, and exponent sum `p + q`, a
nonpositive power-law risk increment puts the cutoff below the real balance point. -/
theorem le_benchmark_of_stepExpr_nonpos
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

/-- For positive cutoff, sample size, scales, and exponent sum `p + q`, a
nonnegative power-law risk increment puts the cutoff above the real balance point. -/
theorem benchmark_le_of_stepExpr_nonneg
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

/-- On positive data sizes, the explicit benchmark
profile satisfies the scalar root identity that turns the signal-decay term
into the noise scale. -/
lemma optimalIndexProfile_root_eq
    (b c p q σ : ℝ)
    (n : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hn : 0 < n) :
    b * c * (optimalIndexProfile b c p q σ n) ^ (-(p + q)) = (σ ^ 2) / (n : ℝ) := by
  have hpq : p + q ≠ 0 := by linarith
  have hbc : 0 < b * c := mul_pos h_b h_c
  have hnoise : 0 < σ ^ 2 / (n : ℝ) := by positivity
  rw [optimalIndexProfile_def, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hbc.le, ← Real.rpow_mul hnoise.le,
    show (1 / (p + q)) * (-(p + q)) = -1 by field_simp,
    show -(1 / (p + q)) * (-(p + q)) = 1 by field_simp,
    Real.rpow_neg_one, Real.rpow_one]
  rw [← mul_assoc, mul_inv_cancel₀ hbc.ne', one_mul]

/-- The real successor bound on the benchmark profile
immediately forces the floor-defined benchmark index below that same
successor. -/
lemma optimalIndex_le_succ_of_benchmark_le
    (b c p q σ : ℝ)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_benchmark :
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤
        (((m + 1 : ℕ) : ℝ))) :
    optimalIndex b c p q σ n ≤ m + 1 := by
  have hprofile_eq :
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) =
        ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
    -- Normalize the benchmark lower bound into the explicit profile spelling
    -- used by `optimalIndex_def`.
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
  have hrealNat :
      ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) ≤
        (((m + 1 : ℕ) : ℝ)) := by
    -- Transport the benchmark lower bound into the exact profile expression
    -- before applying the floor monotonicity lemma.
    calc
      ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))
          = (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := by
              symm
              exact hprofile_eq
      _ ≤ (((m + 1 : ℕ) : ℝ)) := h_benchmark
  -- The floor-defined benchmark index inherits the same successor bound.
  rw [optimalIndex_def]
  exact Nat.floor_le_of_le hrealNat

/-- The explicit benchmark profile lies strictly
below the successor of its floor-defined benchmark index. -/
lemma optimalIndexProfile_lt_succ
    (b c p q σ : ℝ)
    (n : ℕ) :
    optimalIndexProfile b c p q σ n <
      ((optimalIndex b c p q σ n + 1 : ℕ) : ℝ) := by
  -- Unfold the owned floor definition once and apply the standard strict upper
  -- floor bound for nat floors.
  simpa [optimalIndex_def, optimalIndexProfile_def] using
    (Nat.lt_floor_add_one (optimalIndexProfile b c p q σ n))

/-- Every tail signal term above the floor-defined
benchmark is bounded by the benchmark noise scale. -/
lemma signalScale_le_noiseScale_of_optimalIndex_lt
    (b c p q σ : ℝ)
    (n j : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hn : 0 < n)
    (h_tail : optimalIndex b c p q σ n < j) :
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) ≤ (σ ^ 2) / (n : ℝ) ^ 2 := by
  have hpq_pos : 0 < p + q := by
    linarith
  have hprofile_pos : 0 < optimalIndexProfile b c p q σ n := by
    -- The benchmark profile is a product of positive factors at positive data
    -- size.
    rw [optimalIndexProfile_def]
    positivity
  have hj_pos_nat : 0 < j := lt_of_le_of_lt (Nat.zero_le _) h_tail
  have hj_pos : 0 < (j : ℝ) := by
    exact_mod_cast hj_pos_nat
  have hprofile_le_j : optimalIndexProfile b c p q σ n ≤ (j : ℝ) := by
    -- Bridge the floor-defined benchmark to the real profile, then compare the
    -- successor of the floor with the tail index `j`.
    have hprofile_lt :
        optimalIndexProfile b c p q σ n <
          ((optimalIndex b c p q σ n + 1 : ℕ) : ℝ) :=
      optimalIndexProfile_lt_succ b c p q σ n
    have hsucc_le_j : optimalIndex b c p q σ n + 1 ≤ j :=
      Nat.succ_le_of_lt h_tail
    exact le_trans (le_of_lt hprofile_lt) (by exact_mod_cast hsucc_le_j)
  have hpow_le :
      (optimalIndexProfile b c p q σ n) ^ (p + q) ≤ (j : ℝ) ^ (p + q) := by
    -- Move the tail comparison to the positive power `p + q`, where monotonicity
    -- is direct.
    exact Real.rpow_le_rpow hprofile_pos.le hprofile_le_j hpq_pos.le
  have hprofile_pow_pos :
      0 < (optimalIndexProfile b c p q σ n) ^ (p + q) := by
    exact Real.rpow_pos_of_pos hprofile_pos _
  have hnegpow_le :
      (j : ℝ) ^ (-(p + q)) ≤ (optimalIndexProfile b c p q σ n) ^ (-(p + q)) := by
    -- Negative powers are decreasing on positive reals, so the tail index `j`
    -- gives the smaller profile value.
    exact Real.rpow_le_rpow_of_nonpos hprofile_pos hprofile_le_j (by linarith)
  have hscale_nonneg : 0 ≤ b * c / (n : ℝ) := by
    positivity
  have hroot :
      b * c * (optimalIndexProfile b c p q σ n) ^ (-(p + q)) = (σ ^ 2) / (n : ℝ) :=
    optimalIndexProfile_root_eq b c p q σ n h_b h_c h_p h_q h_σ hn
  -- Normalize the benchmark tail term at the profile and then substitute the
  -- exact root identity once.
  calc
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)
        = (b * c / (n : ℝ)) * (j : ℝ) ^ (-(p + q)) := by
            ring
    _ ≤ (b * c / (n : ℝ)) * (optimalIndexProfile b c p q σ n) ^ (-(p + q)) := by
          exact mul_le_mul_of_nonneg_left hnegpow_le hscale_nonneg
    _ = (b * c * (optimalIndexProfile b c p q σ n) ^ (-(p + q))) / (n : ℝ) := by
          ring
    _ = ((σ ^ 2) / (n : ℝ)) / (n : ℝ) := by
          rw [hroot]
    _ = (σ ^ 2) / ((n : ℝ) * (n : ℝ)) := by
          ring
    _ = (σ ^ 2) / (n : ℝ) ^ 2 := by
          simpa [pow_two]

/-- Every signal term at or below the floor-defined
benchmark dominates the benchmark noise scale. -/
lemma noiseScale_le_signalScale_of_le_optimalIndex
    (b c p q σ : ℝ)
    (n j : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hn : 0 < n)
    (hj_pos : 0 < j)
    (h_init : j ≤ optimalIndex b c p q σ n) :
    (σ ^ 2) / (n : ℝ) ^ 2 ≤ b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) := by
  have hprofile_pos : 0 < optimalIndexProfile b c p q σ n := by
    -- The benchmark profile is a product of positive factors at positive data
    -- size.
    rw [optimalIndexProfile_def]
    positivity
  have hj_pos_real : 0 < (j : ℝ) := by
    exact_mod_cast hj_pos
  have hj_le_profile : (j : ℝ) ≤ optimalIndexProfile b c p q σ n := by
    have hbeta_le_profile :
        ((optimalIndex b c p q σ n : ℕ) : ℝ) ≤ optimalIndexProfile b c p q σ n := by
      -- The floor-defined benchmark is always below the explicit profile.
      rw [optimalIndex_def]
      simpa only [optimalIndexProfile_def] using (Nat.floor_le hprofile_pos.le)
    exact le_trans (by exact_mod_cast h_init) hbeta_le_profile
  have hnegpow_le :
      (optimalIndexProfile b c p q σ n) ^ (-(p + q)) ≤ (j : ℝ) ^ (-(p + q)) := by
    -- Negative powers reverse the benchmark-order comparison on positive reals.
    exact Real.rpow_le_rpow_of_nonpos hj_pos_real hj_le_profile (by linarith)
  have hscale_nonneg : 0 ≤ b * c / (n : ℝ) := by
    positivity
  have hroot :
      b * c * (optimalIndexProfile b c p q σ n) ^ (-(p + q)) = (σ ^ 2) / (n : ℝ) :=
    optimalIndexProfile_root_eq b c p q σ n h_b h_c h_p h_q h_σ hn
  -- Normalize the benchmark term at the explicit profile and then move back to
  -- the initial index `j` through the decreasing negative-power profile.
  calc
    (σ ^ 2) / (n : ℝ) ^ 2 = ((σ ^ 2) / (n : ℝ)) / (n : ℝ) := by
          ring
    _ = (b * c * (optimalIndexProfile b c p q σ n) ^ (-(p + q))) / (n : ℝ) := by
          rw [hroot]
    _ = (b * c / (n : ℝ)) * (optimalIndexProfile b c p q σ n) ^ (-(p + q)) := by
          ring
    _ ≤ (b * c / (n : ℝ)) * (j : ℝ) ^ (-(p + q)) := by
          exact mul_le_mul_of_nonneg_left hnegpow_le hscale_nonneg
    _ = b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) := by
          ring

end TsvdEstimation

namespace TsvdDiscrepancy

/-- The explicit coefficient of the TSVD discrepancy-principle benchmark for real parameters
`b`, `c`, `p`, and `q`. -/
@[expose] def indexConstant (b c p q : ℝ) : ℝ :=
  ((b * c) / (p + q - 1)) ^ (1 / (p + q))

/-- The closed form for the TSVD discrepancy-principle coefficient as a real power of
`(b * c) / (p + q - 1)`. -/
theorem indexConstant_def (b c p q : ℝ) :
    indexConstant b c p q =
      ((b * c) / (p + q - 1)) ^ (1 / (p + q)) := by
  rfl

/-- The explicit real-valued TSVD discrepancy-principle benchmark sequence, indexed by
natural sample size and parameterized by the noise scale `σ`. -/
@[expose] def indexBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ indexConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))

/-- At every natural sample size, the TSVD discrepancy-principle benchmark is its coefficient
times the ratio of squared noise scale to sample size raised to the power `-(1 / (p + q))`. -/
theorem indexBenchmark_def (b c p q σ : ℝ) (n : ℕ) :
    indexBenchmark b c p q σ n =
      indexConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))) := by
  rfl

end TsvdDiscrepancy
