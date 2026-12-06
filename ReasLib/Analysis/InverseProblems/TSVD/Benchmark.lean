/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ErrorBenchmark
public import ReasLib.Analysis.InverseProblems.TSVD.TruncationIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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
