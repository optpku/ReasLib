/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A three-point rare-jump law

At index `n`, the law puts total mass `1 / (n + 1)²` equally on the two
jumps `±(n + 1)`, with the remaining mass at zero. The jumps become rarer as
their size increases. The law is square-integrable and centered, and its
variance is one at every index.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

/-- The three-point rare-jump law at index `n` puts mass
`1 - (n + 1)⁻²` at `0` and mass `(2 (n + 1)²)⁻¹` at each of `± (n + 1)`. -/
@[expose] def rareJumpLaw (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) • Measure.dirac (n + 1 : ℝ) +
      ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) • Measure.dirac (-(n + 1 : ℝ))

/-- The rare-jump law is the sum of the Dirac masses at `0` and `± (n + 1)` with the stated
weights. -/
theorem rareJumpLaw_def (n : ℕ) :
    rareJumpLaw n =
      ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) • Measure.dirac 0 +
        ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) • Measure.dirac (n + 1 : ℝ) +
          ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) •
            Measure.dirac (-(n + 1 : ℝ)) :=
  rfl

/-- The rare-jump probability `(n + 1)⁻²` is at most `1`. -/
private lemma rareJumpWeight_le_one (n : ℕ) :
    1 / ((n + 1 : ℝ) ^ (2 : ℕ)) ≤ 1 := by
  -- Proof comment: `(n + 1)^2 ≥ 1`, so its reciprocal is bounded above by `1`.
  have hbase : (1 : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hsq_ge_one : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (2 : ℕ) := by
    nlinarith
  have hsq_ne : ((n + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 := by
    positivity
  have hdiv : 1 / ((n + 1 : ℝ) ^ (2 : ℕ)) ≤ 1 := by
    field_simp [hsq_ne]
    nlinarith
  simpa [one_div] using hdiv

/-- The zero-atom weight in `rareJumpLaw n` is nonnegative. -/
private lemma rareJumpZeroWeight_nonneg (n : ℕ) :
    0 ≤ 1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ)) := by
  -- Proof comment: the zero mass is the complement of the rare-jump probability.
  exact sub_nonneg.mpr (rareJumpWeight_le_one n)

/-- Each side-atom weight in `rareJumpLaw n` is nonnegative. -/
private lemma rareJumpSideWeight_nonneg (n : ℕ) :
    0 ≤ 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) := by
  -- Proof comment: the side weight is a positive reciprocal.
  positivity

/-- Every strongly measurable real function is integrable against the
three-point law `rareJumpLaw n`. -/
private lemma integrable_rareJumpLaw (n : ℕ) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    Integrable f (rareJumpLaw n) := by
  -- Proof comment: each Dirac component is integrable, and finite sums preserve integrability.
  have h0 :
      Integrable f
        (ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) • Measure.dirac 0) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h1 :
      Integrable f
        (ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) • Measure.dirac (n + 1 : ℝ)) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h2 :
      Integrable f
        (ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) •
          Measure.dirac (-(n + 1 : ℝ))) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  simpa [rareJumpLaw] using
    (integrable_add_measure).2
      ⟨(integrable_add_measure).2 ⟨h0, h1⟩, h2⟩

/-- Integrating a real function against `rareJumpLaw n` reduces to
the corresponding three-point weighted average. -/
private lemma integral_rareJumpLaw (n : ℕ) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂rareJumpLaw n =
      (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) * f 0 +
        (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * f (n + 1 : ℝ) +
          (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * f (-(n + 1 : ℝ)) := by
  -- Proof comment: expand the measure into three scaled Dirac masses and evaluate each integral.
  have hzero_nonneg : 0 ≤ 1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ)) := rareJumpZeroWeight_nonneg n
  have hside_nonneg : 0 ≤ 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) := rareJumpSideWeight_nonneg n
  have h0 :
      Integrable f
        (ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) • Measure.dirac 0) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h1 :
      Integrable f
        (ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) • Measure.dirac (n + 1 : ℝ)) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h2 :
      Integrable f
        (ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) •
          Measure.dirac (-(n + 1 : ℝ))) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h01 :
      Integrable f
        (ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) • Measure.dirac 0 +
          ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) •
            Measure.dirac (n + 1 : ℝ)) := by
    exact (integrable_add_measure).2 ⟨h0, h1⟩
  rw [rareJumpLaw, integral_add_measure h01 h2, integral_add_measure h0 h1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac' f 0 hf, integral_dirac' f (n + 1 : ℝ) hf,
    integral_dirac' f (-(n + 1 : ℝ)) hf]
  change
    (ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ)))).toReal * f 0 +
        (ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))))).toReal * f (n + 1 : ℝ) +
          (ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))))).toReal * f (-(n + 1 : ℝ)) =
      (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) * f 0 +
        (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * f (n + 1 : ℝ) +
          (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * f (-(n + 1 : ℝ))
  rw [ENNReal.toReal_ofReal hzero_nonneg, ENNReal.toReal_ofReal hside_nonneg]

/-- Under `rareJumpLaw n`, the event `x ≠ 0` has mass `(n + 1)⁻²`. -/
theorem rareJumpLaw_nonzero_event (n : ℕ) :
    rareJumpLaw n {x : ℝ | x ≠ 0} =
      ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
  -- Proof comment: only the two atoms at `± (n + 1)` contribute to `{x | x ≠ 0}`.
  have hne : (n + 1 : ℝ) ≠ 0 := by
    positivity
  have hneg' : (-1 + -(n : ℝ)) ≠ 0 := by
    nlinarith
  have hside_nonneg : 0 ≤ 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) := rareJumpSideWeight_nonneg n
  have hside_add :
      ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) +
          ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) =
        ENNReal.ofReal
          (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) + 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) := by
    exact (ENNReal.ofReal_add hside_nonneg hside_nonneg).symm
  calc
    rareJumpLaw n {x : ℝ | x ≠ 0}
        = ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) +
            ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) := by
            simp [rareJumpLaw, hne, hneg']
    _ = ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
          rw [hside_add]
          have hsq_ne : ((n + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 := by
            positivity
          congr 1
          field_simp [hsq_ne]
          ring

/-- Under `rareJumpLaw n`, the event `|x| = n + 1` has mass
`(n + 1)⁻²`. -/
theorem rareJumpLaw_abs_eq_event (n : ℕ) :
    rareJumpLaw n {x : ℝ | |x| = (n + 1 : ℝ)} =
      ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
  -- Proof comment: the atoms at `n + 1` and `-(n + 1)` both lie on the same absolute-value shell.
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by
    positivity
  have hzero_ne : (0 : ℝ) ≠ (n + 1 : ℝ) := by
    linarith
  have habs_pos : |(n + 1 : ℝ)| = (n + 1 : ℝ) := by
    rw [abs_of_nonneg hpos.le]
  have habs_neg : |(-(n + 1 : ℝ))| = (n + 1 : ℝ) := by
    rw [abs_of_nonpos]
    · ring
    · linarith
  have hneg_eq : (-1 + -(n : ℝ)) = -(n + 1 : ℝ) := by
    ring
  have habs_neg' : |(-1 + -(n : ℝ))| = (n + 1 : ℝ) := by
    rw [hneg_eq, habs_neg]
  calc
    rareJumpLaw n {x : ℝ | |x| = (n + 1 : ℝ)}
        = ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) +
            ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) := by
            simp [rareJumpLaw, hzero_ne, habs_pos, habs_neg', add_assoc]
    _ = ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
          have hside_nonneg : 0 ≤ 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) := rareJumpSideWeight_nonneg n
          rw [(ENNReal.ofReal_add hside_nonneg hside_nonneg).symm]
          have hsq_ne : ((n + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 := by
            positivity
          congr 1
          field_simp [hsq_ne]
          ring

/-- `rareJumpLaw n` is a probability measure. -/
instance rareJumpLaw_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (rareJumpLaw n) := by
  -- Proof comment: the three Dirac masses carry the full probability mass `1`.
  refine ⟨?_⟩
  have hzero_nonneg : 0 ≤ 1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ)) := rareJumpZeroWeight_nonneg n
  have hside_nonneg : 0 ≤ 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) := rareJumpSideWeight_nonneg n
  have hside_sum_nonneg :
      0 ≤ 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) + 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) := by
    nlinarith
  have hside_add :
      ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) +
          ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) =
        ENNReal.ofReal
          (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) + 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) := by
    exact (ENNReal.ofReal_add hside_nonneg hside_nonneg).symm
  calc
    rareJumpLaw n Set.univ
        = ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) +
            ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) +
              ENNReal.ofReal (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) := by
            simp [rareJumpLaw, add_assoc]
    _ = ENNReal.ofReal (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) +
          ENNReal.ofReal
            (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) + 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) := by
          rw [add_assoc, hside_add]
    _ =
        ENNReal.ofReal
          ((1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) +
            (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) + 1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))))) := by
          rw [← ENNReal.ofReal_add hzero_nonneg hside_sum_nonneg]
    _ = 1 := by
          have hsq_ne : ((n + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 := by
            positivity
          have hweights :
              (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ)) +
                  (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))) +
                    1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ))))) = (1 : ℝ) := by
            field_simp [hsq_ne]
            ring
          rw [hweights]
          norm_num

/-- The rare-jump law is centered, has variance `1`, and lies in
`L²`. -/
theorem rareJumpLaw_moments (n : ℕ) :
    MemLp id 2 (rareJumpLaw n) ∧ (∫ x, x ∂ rareJumpLaw n) = 0 ∧ Var[id; rareJumpLaw n] = 1 := by
  -- Proof comment: the law is symmetric at `± (n + 1)`, so the mean is `0`, the second moment is
  -- `1`, and the finite support gives square-integrability.
  have hmean : (∫ x, x ∂ rareJumpLaw n) = 0 := by
    -- Proof comment: the two side atoms cancel because the law is symmetric.
    calc
      ∫ x, x ∂ rareJumpLaw n
          = (1 - 1 / ((n + 1 : ℝ) ^ (2 : ℕ))) * (0 : ℝ) +
              (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * (n + 1 : ℝ) +
                (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * (-(n + 1 : ℝ)) := by
              simpa using integral_rareJumpLaw n stronglyMeasurable_id
      _ = 0 := by ring
  have hsecond : ∫ x, x ^ (2 : ℕ) ∂ rareJumpLaw n = 1 := by
    -- Proof comment: each side atom contributes `1 / 2`, while the atom at `0`
    -- contributes nothing.
    calc
      ∫ x, x ^ (2 : ℕ) ∂ rareJumpLaw n
          = (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * ((n + 1 : ℝ) ^ (2 : ℕ)) +
              (1 / (2 * ((n + 1 : ℝ) ^ (2 : ℕ)))) * ((n + 1 : ℝ) ^ (2 : ℕ)) := by
              rw [integral_rareJumpLaw n (f := fun x : ℝ ↦ x ^ (2 : ℕ)) (by fun_prop)]
              ring
      _ = 1 := by
            have hsq_ne : ((n + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 := by
              positivity
            field_simp [hsq_ne]
            norm_num
  have hmemLp : MemLp id 2 (rareJumpLaw n) := by
    -- Proof comment: a finite sum of Dirac masses has integrable square.
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 <| by
      simpa using
        (integrable_rareJumpLaw n (f := fun x : ℝ ↦ x ^ (2 : ℕ)) (by fun_prop))
  have hvar : Var[id; rareJumpLaw n] = 1 := by
    -- Proof comment: rewrite the variance as `E[X^2] - E[X]^2` and substitute the two moments.
    calc
      Var[id; rareJumpLaw n]
          = ∫ x, x ^ (2 : ℕ) ∂ rareJumpLaw n - (∫ x, x ∂ rareJumpLaw n) ^ (2 : ℕ) := by
              simpa using (variance_eq_sub hmemLp)
      _ = 1 := by
            rw [hsecond, hmean]
            ring
  exact ⟨hmemLp, hmean, hvar⟩

end ProbabilityTheory
