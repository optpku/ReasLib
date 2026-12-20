/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.PNat.Notation
public import ReasLib.Analysis.InverseProblems.TSVD.Objective
public import ReasLib.Analysis.InverseProblems.TSVD.ScalarResidual
import Mathlib.Tactic.Linarith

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

open scoped Asymptotics

/-- Suppose `b, c, σ > 0` and `p, q > 1`. At every sufficiently large sample
size `n` and every cutoff `j ≤ n`, assume the raw squared TSVD data residual
equals the strict power-law tail of exponent `p + q` scaled by `b * c`,
plus `σ ^ 2 / n` per unretained noise mode. If the cutoffs `m n ≤ n`
eventually have residual at most `σ ^ 2` and, for positive cutoffs, residual
at the preceding index at least `σ ^ 2`, then `m` is asymptotically
equivalent to `indexBenchmark b c p q σ`. The scalar proof uses integral
tail bounds to place the cutoff within one of the benchmark. -/
theorem isEquivalent_indexBenchmark
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (b c p q σ : ℝ) (m : ℕ → ℕ)
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerResidualModel
      (fun n m ↦ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2) b c p q σ)
    (hchoice : IsDiscrepancyChoiceFamily K d Rtsvd σ m) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (m n : ℝ)) (indexBenchmark b c p q σ) := by
  exact isEquivalent_of_powerResidualModel hb hc (by linarith) hσ hmodel hchoice

/-- For positive `b, c, σ` and `p, q > 1`, a TSVD cutoff family that
eventually satisfies the adjacent threshold rule has the asymptotic order of
`indexBenchmark b c p q σ` under the exact power-law model for the raw squared
residual on all admissible cutoffs at sufficiently large sample sizes. -/
theorem isTheta_indexBenchmark
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (b c p q σ : ℝ) (m : ℕ → ℕ)
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerResidualModel
      (fun n m ↦ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2) b c p q σ)
    (hchoice : IsDiscrepancyChoiceFamily K d Rtsvd σ m) :
    (fun n ↦ (m n : ℝ)) =Θ[Filter.atTop] indexBenchmark b c p q σ :=
  (isEquivalent_indexBenchmark K d Rtsvd b c p q σ m
    hb hc hp hq hσ hmodel hchoice).isTheta

end

end TsvdDiscrepancy

end
