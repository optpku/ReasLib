/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Data.PNat.Notation
public import ReasLib.Analysis.InverseProblems.TSVD.Objective
public import ReasLib.Analysis.InverseProblems.TSVD.ScalarResidual

/-!
# The discrepancy principle for TSVD

The normalized equality rule compares the squared data residual divided by the
positive sample size with the noise variance `σ ^ 2`, and its families satisfy
the rule at every positive sample size. The adjacent cutoff rule compares the
raw squared residual with the total noise threshold, and its families satisfy
the rule eventually.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace TsvdDiscrepancy

universe u v

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At positive sample size `n`, a TSVD truncation index `m` is a normalized discrepancy
choice if it lies in the closed interval from `0` to `n` and the squared data
residual of `Rtsvd n m` under `K n`, divided by `n`, equals `σ ^ 2`. -/
@[expose] def IsNormalizedDiscrepancyChoiceAt
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (m : ℕ) : Prop :=
  m ∈ TsvdEstimation.admissibleIndexSet (n : ℕ) ∧
    ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2 / ((n : ℕ) : ℝ) = σ ^ 2

/-- A normalized TSVD discrepancy choice is equivalent to admissibility of the truncation
index and equality of the normalized squared data residual with `σ ^ 2`. -/
theorem isNormalizedDiscrepancyChoiceAt_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (m : ℕ) :
    IsNormalizedDiscrepancyChoiceAt K d Rtsvd σ n m ↔
      m ∈ TsvdEstimation.admissibleIndexSet (n : ℕ) ∧
        ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2 / ((n : ℕ) : ℝ) = σ ^ 2 := by
  rfl

/-- A normalized TSVD discrepancy family selects an admissible truncation index at
every positive sample size `n` with squared data residual divided by `n` equal to
`σ ^ 2`. -/
@[expose] def IsNormalizedDiscrepancyChoiceFamily
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (mDiscrep : ℕ → ℕ) : Prop :=
  ∀ n : ℕ+, IsNormalizedDiscrepancyChoiceAt K d Rtsvd σ n (mDiscrep n)

/-- A TSVD truncation-index family satisfies the normalized discrepancy rule exactly
when its index satisfies the pointwise normalized condition at every positive
sample size. -/
theorem isNormalizedDiscrepancyChoiceFamily_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (mDiscrep : ℕ → ℕ) :
    IsNormalizedDiscrepancyChoiceFamily K d Rtsvd σ mDiscrep ↔
      ∀ n : ℕ+, IsNormalizedDiscrepancyChoiceAt K d Rtsvd σ n (mDiscrep n) := by
  rfl

/-- A TSVD cutoff satisfies the adjacent threshold rule for the raw squared data
residual. At positive sample size `n`, mode variance `σ ^ 2 / n` gives the total
noise threshold `σ ^ 2` for this residual. -/
@[expose] def IsDiscrepancyChoiceAt
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n m : ℕ) : Prop :=
  IsResidualDiscrepancyChoiceAt
    (fun n m ↦ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2) σ n m

/-- A TSVD discrepancy choice is a cutoff `m ≤ n` at which the raw squared
residual is at most `σ ^ 2`. For positive `m`, the residual at `m - 1` must
also be at least `σ ^ 2`. -/
theorem isDiscrepancyChoiceAt_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n m : ℕ) :
    IsDiscrepancyChoiceAt K d Rtsvd σ n m ↔
      m ≤ n ∧ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2 ≤ σ ^ 2 ∧
        (0 < m → σ ^ 2 ≤ ‖K n (Rtsvd n (m - 1) (d n)) - d n‖ ^ 2) := by
  rfl

/-- An asymptotic TSVD discrepancy family satisfies the adjacent threshold rule
at every sufficiently large sample size. -/
@[expose] def IsDiscrepancyChoiceFamily
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, IsDiscrepancyChoiceAt K d Rtsvd σ n (m n)

/-- A TSVD cutoff family is a discrepancy family exactly when its cutoffs
eventually satisfy the pointwise adjacent threshold rule. -/
theorem isDiscrepancyChoiceFamily_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (m : ℕ → ℕ) :
    IsDiscrepancyChoiceFamily K d Rtsvd σ m ↔
      ∀ᶠ n in Filter.atTop, IsDiscrepancyChoiceAt K d Rtsvd σ n (m n) := by
  rfl

end

end TsvdDiscrepancy

end
