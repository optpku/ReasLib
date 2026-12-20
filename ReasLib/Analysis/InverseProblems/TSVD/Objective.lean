/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.EstimationObjective
public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Predictive risk and cross-validation for truncated singular value decomposition

For data size `n` and truncation index `m`, the prediction objective measures
the reconstruction error after applying the forward map and divides its expected
squared norm by `n`. Expected generalized cross-validation divides the expected
normalized squared residual against the noisy data by `(1 - m/n)²` and restricts
the admissible indices to `m < n`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TsvdGcv

open scoped TsvdEstimation.Notation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The denominator-valid TSVD truncation indices for expected GCV at data size
`n`, obtained by restricting the TSVD admissible set `𝒵(n)` to the indices
with `m < n`. For positive `n`, this excludes the singular endpoint `m = n`,
where the GCV denominator vanishes. At `n = 0`, the restricted set is empty. -/
@[expose] def gcvAdmissibleIndexSet : ℕ → Set ℕ :=
  fun n ↦ {m | m ∈ 𝒵(n) ∧ m < n}

/-- Membership in `gcvAdmissibleIndexSet n` means membership in the
TSVD admissible set together with the denominator-valid inequality `m < n`. -/
@[simp] theorem mem_gcvAdmissibleIndexSet_iff (n m : ℕ) :
    m ∈ gcvAdmissibleIndexSet n ↔
      m ∈ 𝒵(n) ∧ m < n := by
  -- Unfold the owned admissible-set wrapper once to expose its pair of
  -- defining side conditions.
  rfl

/-- The TSVD GCV-valid admissible set is contained in the TSVD admissible set
`𝒵(n)`. -/
theorem gcvAdmissibleIndexSet_subset_admissibleIndexSet (n : ℕ) :
    gcvAdmissibleIndexSet n ⊆ 𝒵(n) := by
  -- Membership in the GCV-valid set already contains the source admissibility
  -- component.
  intro m hm
  exact (mem_gcvAdmissibleIndexSet_iff n m).1 hm |>.1

/-- The concrete `n`-indexed expected GCV objective for a TSVD reconstruction
family `R n m`, written as the expected normalized squared residual divided by
the TSVD complement-trace factor `(1 - m / n)^2`. -/
@[expose] def expectedObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) :
    ℕ → ℕ → ℝ :=
  fun n m ↦
    (∫ ω, ‖K n (R n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) ∂μ) /
      (1 - (m : ℝ) / (n : ℝ)) ^ 2

/-- At data size `n` and truncation index `m`, the expected GCV objective equals
the integral of the squared data residual divided by `n` inside the integrand,
with the integral divided by the squared TSVD complement-trace factor. -/
@[simp] theorem expectedObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (n m : ℕ) :
    expectedObjective μ K R fTrue η n m =
      (∫ ω, ‖K n (R n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) ∂μ) /
        (1 - (m : ℝ) / (n : ℝ)) ^ 2 := by
  -- The expected GCV objective is defined by this concrete residual quotient.
  rfl


/-- For positive data size, the GCV-valid admissible
set is exactly the predecessor interval `Set.Icc 0 (n - 1)`. -/
lemma gcvAdmissibleIndexSet_eq_Icc_pred
    (n : ℕ)
    (hn : 0 < n) :
    TsvdGcv.gcvAdmissibleIndexSet n = Set.Icc 0 (n - 1) := by
  ext m
  rw [TsvdGcv.mem_gcvAdmissibleIndexSet_iff]
  constructor
  · intro hm
    refine ⟨hm.1.1, ?_⟩
    omega
  · intro hm
    refine ⟨?_, ?_⟩
    · exact ⟨hm.1, le_trans hm.2 (Nat.pred_le _)⟩
    · exact lt_of_le_of_lt hm.2 (Nat.pred_lt (Nat.ne_of_gt hn))

/-- The TSVD GCV numerator is the expected normalized
squared residual before dividing by the trace-gap factor. -/
@[expose] def expectedResidualObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H)
    (η : ℕ → Ω → F) :
    ℕ → ℕ → ℝ :=
  fun n m ↦
    ∫ ω, ‖K n (Rtsvd n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) ∂μ

/-- At cutoff `m` and sample size `n`, the expected residual numerator integrates
the squared residual against the noisy datum, normalized by `n`. -/
theorem expectedResidualObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H)
    (η : ℕ → Ω → F)
    (n m : ℕ) :
    expectedResidualObjective μ K Rtsvd fTrue η n m =
      ∫ ω, ‖K n (Rtsvd n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) ∂μ :=
  rfl

/-- The expected TSVD GCV objective is its normalized residual numerator divided
by the squared trace gap. -/
lemma expectedObjective_eq_residual_div_traceGapSq
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H)
    (η : ℕ → Ω → F)
    (n m : ℕ) :
    TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m =
      expectedResidualObjective μ K Rtsvd fTrue η n m /
        (1 - (m : ℝ) / (n : ℝ)) ^ 2 := by
  rfl

/-- For `m < n`, the expected TSVD GCV objective equals the normalized residual
numerator multiplied by `n²` and divided by the squared natural gap `(n - m)²`. -/
lemma expectedObjective_eq_gapResidualQuotient
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H)
    (η : ℕ → Ω → F)
    {n m : ℕ}
    (hm_lt : m < n) :
    TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m =
      (((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m) /
        (((n - m : ℕ) : ℝ) ^ 2) := by
  have hm_le : m ≤ n := Nat.le_of_lt hm_lt
  have hn_pos_nat : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hm_lt
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hgap_pos_nat : 0 < n - m := Nat.sub_pos_of_lt hm_lt
  have hgap_pos : 0 < (((n - m : ℕ) : ℝ)) := by
    exact_mod_cast hgap_pos_nat
  have hgap :
      1 - (m : ℝ) / (n : ℝ) = (((n - m : ℕ) : ℝ) / (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    rw [Nat.cast_sub hm_le]
    field_simp [hn_ne]
  calc
    TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m
        = expectedResidualObjective μ K Rtsvd fTrue η n m /
            (1 - (m : ℝ) / (n : ℝ)) ^ 2 := by
              rw [expectedObjective_eq_residual_div_traceGapSq]
    _ = expectedResidualObjective μ K Rtsvd fTrue η n m /
          ((((n - m : ℕ) : ℝ) / (n : ℝ)) ^ 2) := by
            rw [hgap]
    _ = (((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m) /
          (((n - m : ℕ) : ℝ) ^ 2) := by
            field_simp [hn_pos.ne', hgap_pos.ne']

/-- The expected residual objective is always
nonnegative because it integrates a nonnegative normalized squared residual. -/
lemma expectedResidualObjective_nonneg
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H)
    (η : ℕ → Ω → F)
    (n m : ℕ) :
    0 ≤ expectedResidualObjective μ K Rtsvd fTrue η n m := by
  -- Unfold the owned numerator and use pointwise nonnegativity of the squared
  -- residual integrand.
  unfold expectedResidualObjective
  exact MeasureTheory.integral_nonneg fun _ ↦ by positivity

end

end TsvdGcv
