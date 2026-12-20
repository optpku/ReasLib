/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Empirical mean and squared deviation

This module defines the arithmetic mean of a finite real sample and its average
squared deviation about a given center. Both are zero on the empty sample.
Deviations about the sample mean sum to zero, so the total squared deviation
about any center equals the total about the sample mean plus the sample size
times the squared distance between the two centers.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

namespace ProbabilityTheory

universe u

variable {ι : Type u} [Fintype ι]

/-- The arithmetic mean of a finite observed real sample, equal to zero for an empty sample. -/
@[expose]
def sampleMean (d : ι → ℝ) : ℝ :=
  (∑ i, d i) / Fintype.card ι

/-- The defining finite-sum formula for `sampleMean`. -/
theorem sampleMean_eq_sum_div_card (d : ι → ℝ) :
    sampleMean d = (∑ i, d i) / Fintype.card ι := by
  rfl

/-- The average squared deviation of a finite real sample from a specified center, equal to zero
for an empty sample. -/
@[expose]
def meanSquaredDeviation (mean : ℝ) (d : ι → ℝ) : ℝ :=
  (∑ i, (d i - mean) ^ 2) / Fintype.card ι

/-- The defining finite-sum formula for `meanSquaredDeviation`. -/
theorem meanSquaredDeviation_eq_sum_div_card (mean : ℝ) (d : ι → ℝ) :
    meanSquaredDeviation mean d = (∑ i, (d i - mean) ^ 2) / Fintype.card ι := by
  rfl

variable [Nonempty ι]

/-- The sum of the deviations of a finite nonempty real sample from its sample mean is zero. -/
lemma sum_sub_sampleMean_eq_zero (d : ι → ℝ) :
    ∑ i, (d i - sampleMean d) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ‹Nonempty ι›))
  -- Rewrite the sum of centered observations using the defining formula for the sample mean.
  calc
    ∑ i, (d i - sampleMean d)
        = ∑ i, d i - ∑ i, sampleMean d := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ i, d i - (Fintype.card ι : ℝ) * sampleMean d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ i, d i - (Fintype.card ι : ℝ) * ((∑ i, d i) / Fintype.card ι) := by
          rw [sampleMean_eq_sum_div_card]
    _ = 0 := by
          field_simp [hcard]
          ring

/-- For a finite nonempty real sample, the squared loss about an arbitrary center is the
squared loss about the sample mean plus the sample size times the squared distance between
the center and the sample mean. -/
lemma sum_sub_sq_eq_sum_sub_sampleMean_sq_add (d : ι → ℝ) (mean : ℝ) :
    ∑ i, (d i - mean) ^ 2
      = ∑ i, (d i - sampleMean d) ^ 2
          + (Fintype.card ι : ℝ) * (mean - sampleMean d) ^ 2 := by
  have hzero : ∑ i, (d i - sampleMean d) = 0 := sum_sub_sampleMean_eq_zero d
  have hexpand :
      ∀ i,
        (d i - mean) ^ 2
          = (d i - sampleMean d) ^ 2
              + 2 * (sampleMean d - mean) * (d i - sampleMean d)
              + (sampleMean d - mean) ^ 2 := by
    intro i
    ring
  -- Expand the square and let the centered linear term vanish by the previous lemma.
  calc
    ∑ i, (d i - mean) ^ 2
        = ∑ i,
            ((d i - sampleMean d) ^ 2
              + 2 * (sampleMean d - mean) * (d i - sampleMean d)
              + (sampleMean d - mean) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hexpand i]
    _ = ∑ i, (d i - sampleMean d) ^ 2
          + 2 * (sampleMean d - mean) * ∑ i, (d i - sampleMean d)
          + (Fintype.card ι : ℝ) * (sampleMean d - mean) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ i, (d i - sampleMean d) ^ 2
          + (Fintype.card ι : ℝ) * (sampleMean d - mean) ^ 2 := by
          rw [hzero, mul_zero, add_zero]
    _ = ∑ i, (d i - sampleMean d) ^ 2
          + (Fintype.card ι : ℝ) * (mean - sampleMean d) ^ 2 := by
          ring

end ProbabilityTheory
