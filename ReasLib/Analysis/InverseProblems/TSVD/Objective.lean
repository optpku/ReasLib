/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError

/-!
# Objective functions for truncated singular value decomposition

For data size `n` and truncation index `m`, the estimation objective
averages the squared reconstruction error. The prediction objective
measures that error after applying the forward map and divides its
expected squared norm by `n`. Expected generalized cross-validation
instead uses the normalized squared residual against the noisy data and
divides by `(1 - m/n)²`. The estimation index set includes `0 ≤ m ≤ n`,
while the cross-validation index set requires `m < n`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The admissible TSVD truncation indices at data size `n` form the closed
natural interval from `0` to `n`. -/
@[expose] def admissibleIndexSet : ℕ → Set ℕ :=
  fun n ↦ Set.Icc 0 n

namespace Notation

/-- Scoped notation for the admissible TSVD truncation-index family. -/
scoped notation "𝒵" => admissibleIndexSet

/-- Scoped notation for the admissible TSVD truncation indices at data size `n`. -/
scoped notation "𝒵(" n ")" => admissibleIndexSet n

end Notation

open scoped TsvdEstimation.Notation

/-- An index `m` belongs to `𝒵(n)` exactly when it lies in the closed
interval `Set.Icc 0 n`, that is, when `0 ≤ m ∧ m ≤ n`. -/
@[simp] theorem mem_admissibleIndexSet_iff (n m : ℕ) :
    m ∈ 𝒵(n) ↔ m ∈ Set.Icc 0 n := by
  rfl

/-- The TSVD expected squared estimation-error objective at data size `n` and
truncation index `m` uses the reconstruction map `R n m`, forward map `K n`,
reference element `fTrue`, and noise function `η n` under the measure `μ`. -/
@[expose] def expectedSqErrorObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) : ℕ → ℕ → ℝ :=
  fun n m ↦ FilterRegularization.expectedSqEstimationError μ (R n m) (K n) fTrue (η n)

/-- At data size `n` and truncation index `m`, the objective equals the
pointwise expected squared estimation error for `R n m`, `K n`, `fTrue`,
and `η n` under `μ`. -/
@[simp] theorem expectedSqErrorObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (n m : ℕ) :
    expectedSqErrorObjective μ K R fTrue η n m =
      FilterRegularization.expectedSqEstimationError μ (R n m) (K n) fTrue (η n) := by
  rfl

/-- At data size `n` and truncation index `m`, the expected predictive risk is the
Bochner integral against `μ` of the squared norm of the forward image under `K n`
of the reconstruction error for `R n m`, `fTrue`, and noise `η n`, divided inside
the integrand by `n`. -/
@[expose] def expectedPredictiveRiskObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) : ℕ → ℕ → ℝ :=
  fun n m ↦
    ∫ ω, ‖K n (FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 / (n : ℝ) ∂μ

/-- The expected predictive-risk objective evaluated at `n` and `m` equals the
integral against `μ` of the squared forward reconstruction error divided by
the data size `n` inside the integrand. -/
@[simp] theorem expectedPredictiveRiskObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (n m : ℕ) :
    expectedPredictiveRiskObjective μ K R fTrue η n m =
      ∫ ω,
        ‖K n (FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 /
          (n : ℝ) ∂μ := by
  rfl

end

end TsvdEstimation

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

end

end TsvdGcv
