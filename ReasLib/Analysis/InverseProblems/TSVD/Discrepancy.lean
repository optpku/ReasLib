/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Data.PNat.Notation
public import ReasLib.Analysis.InverseProblems.TSVD.Objective

/-!
# The discrepancy principle for TSVD

At a positive sample size `n`, a truncation index is a discrepancy choice if it
lies between zero and `n` and its squared data residual divided by `n` equals
the noise variance `σ ^ 2`. A discrepancy family satisfies this condition at
every positive sample size.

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

/-- At positive sample size `n`, a TSVD truncation index `m` is a discrepancy-principle
choice if it lies in the closed interval from `0` to `n` and the squared data
residual of `Rtsvd n m` under `K n`, divided by `n`, equals `σ ^ 2`. -/
@[expose] def IsDiscrepancyChoiceAt
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (m : ℕ) : Prop :=
  m ∈ TsvdEstimation.admissibleIndexSet (n : ℕ) ∧
    ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2 / ((n : ℕ) : ℝ) = σ ^ 2

/-- A TSVD discrepancy choice is equivalent to admissibility of the truncation
index and equality of the normalized squared data residual with `σ ^ 2`. -/
theorem isDiscrepancyChoiceAt_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (m : ℕ) :
    IsDiscrepancyChoiceAt K d Rtsvd σ n m ↔
      m ∈ TsvdEstimation.admissibleIndexSet (n : ℕ) ∧
        ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2 / ((n : ℕ) : ℝ) = σ ^ 2 := by
  rfl

/-- A TSVD discrepancy-choice family selects an admissible truncation index at
every positive sample size `n` with squared data residual divided by `n` equal to
`σ ^ 2`. -/
@[expose] def IsDiscrepancyChoiceFamily
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (mDiscrep : ℕ → ℕ) : Prop :=
  ∀ n : ℕ+, IsDiscrepancyChoiceAt K d Rtsvd σ n (mDiscrep n)

/-- A TSVD truncation-index family satisfies the discrepancy principle exactly
when its index satisfies the pointwise discrepancy condition at every positive
sample size. -/
theorem isDiscrepancyChoiceFamily_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (mDiscrep : ℕ → ℕ) :
    IsDiscrepancyChoiceFamily K d Rtsvd σ mDiscrep ↔
      ∀ n : ℕ+, IsDiscrepancyChoiceAt K d Rtsvd σ n (mDiscrep n) := by
  rfl

end

end TsvdDiscrepancy

end
