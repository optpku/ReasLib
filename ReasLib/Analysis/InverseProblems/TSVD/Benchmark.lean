/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

/-!
# Power-law benchmarks for truncated singular value decomposition

The estimation benchmark floors a real power-law profile to obtain a
truncation index. The module gives the filter threshold associated with
that integer index, the power-law benchmark for the threshold, and the
constant in the expected squared estimation-error benchmark. The
discrepancy principle has a separate real index benchmark with the same
exponent on the noise variance divided by sample size and a different
coefficient.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TsvdEstimation

/-- The explicit truncated singular value decomposition (TSVD) benchmark truncation-index
sequence gives, at each sample size, the natural floor of a product of real powers. -/
@[expose] def optimalIndex (b c p q σ : ℝ) : ℕ → ℕ :=
  fun n ↦
    Nat.floor
      (((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))))

/-- The pointwise natural floor formula for the TSVD benchmark truncation index, valid for
all real parameters and all natural sample sizes. -/
theorem optimalIndex_def (b c p q σ : ℝ) (n : ℕ) :
    optimalIndex b c p q σ n =
      Nat.floor
        (((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))) := by
  rfl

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

/-- The explicit asymptotic coefficient in the TSVD expected squared estimation-error benchmark,
as a function of the real parameters `b`, `c`, `p`, and `q`. -/
@[expose] def optimalErrorConstant (b c p q : ℝ) : ℝ :=
  ((p + q) / ((p + 1) * (q - 1))) * ((b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q)))

/-- The closed form for the TSVD benchmark error coefficient for all real parameters. -/
theorem optimalErrorConstant_def (b c p q : ℝ) :
    optimalErrorConstant b c p q =
      ((p + q) / ((p + 1) * (q - 1))) *
        ((b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q))) :=
  rfl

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
