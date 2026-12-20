/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ActiveSet

/-!
# Strict complementarity on the active set

Strict complementarity requires each constraint with zero value at the
given point to have a positive multiplier. When the multipliers are
nonnegative on the active set, failure of strict complementarity is
equivalent to the existence of an active index with zero multiplier.
-/

public section

namespace ActiveSet

universe u v

variable {H : Type u} {ι : Type v}

/-- The strict complementarity condition for `c`, `f`, and `μ` requires every
active constraint to have a strictly positive multiplier. -/
@[expose] def StrictComplementarity (c : ι → H → ℝ) (f : H) (μ : ι → ℝ) : Prop :=
  ∀ i, i ∈ ActiveSet.active c f → 0 < μ i

/-- `StrictComplementarity c f μ` is equivalent to requiring `0 < μ i`
whenever the corresponding constraint value `c i f` vanishes. -/
theorem strictComplementarity_iff (c : ι → H → ℝ) (f : H) (μ : ι → ℝ) :
    StrictComplementarity c f μ ↔ ∀ i, c i f = 0 → 0 < μ i := by
  constructor
  · intro hsc i hi
    -- Convert the textbook equality `c i f = 0` into active-set membership.
    exact hsc i ((ActiveSet.mem_active c f i).2 hi)
  · intro hpos i hi
    -- Rewrite active-set membership back to the defining equality of an active constraint.
    exact hpos i ((ActiveSet.mem_active c f i).1 hi)

/-- Under strict complementarity, every active constraint has a strictly
positive multiplier. -/
theorem StrictComplementarity.pos_of_mem_active {c : ι → H → ℝ} {f : H} {μ : ι → ℝ}
    (hsc : StrictComplementarity c f μ) {i : ι}
    (hi : i ∈ ActiveSet.active c f) :
    0 < μ i := by
  -- This is the defining projection of strict complementarity at the active index `i`.
  exact hsc i hi

/-- If the multipliers at all active indices are nonnegative, strict
complementarity fails exactly when some active index has a zero multiplier. -/
theorem not_strictComplementarity_iff_exists_zero_active_multiplier
    {c : ι → H → ℝ} {f : H} {μ : ι → ℝ}
    (hnonneg : ∀ i, i ∈ ActiveSet.active c f → 0 ≤ μ i) :
    ¬ StrictComplementarity c f μ ↔ ∃ i, i ∈ ActiveSet.active c f ∧ μ i = 0 := by
  classical
  constructor
  · intro hnot
    change ¬ (∀ i, i ∈ ActiveSet.active c f → 0 < μ i) at hnot
    push Not at hnot
    obtain ⟨i, hi, hle⟩ := hnot
    exact ⟨i, hi, le_antisymm hle (hnonneg i hi)⟩
  · rintro ⟨i, hi, hzero⟩ hsc
    exact (ne_of_gt (hsc.pos_of_mem_active hi)) hzero

end ActiveSet
