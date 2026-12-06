/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError

/-!
# Estimation objective for truncated singular value decomposition

At data size `n`, the admissible truncation indices form the closed natural
interval from `0` to `n`. The estimation objective averages the squared
reconstruction error for each data size and truncation index.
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

end

end TsvdEstimation
