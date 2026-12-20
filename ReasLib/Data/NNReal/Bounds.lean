/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Positive interval bounds for nonnegative real sequences

`NNReal.HasPositiveIntervalBounds` says that a sequence lies in a common
closed interval with a strictly positive lower endpoint. This is equivalent
to pointwise upper and lower bounds with the same endpoints. The file also
shows that a positive lower bound gives a positive real product with a
positive coefficient, and that flooring a nonempty family at a given
value bounds the infimum of its range from below.
-/

public section

namespace NNReal

/-- The range of a sequence of nonnegative real numbers lies in one closed interval
with strictly positive lower endpoint. -/
@[expose] def HasPositiveIntervalBounds (L : ℕ → NNReal) : Prop :=
  ∃ lower upper : NNReal, 0 < lower ∧ Set.range L ⊆ Set.Icc lower upper

/-- Containment in a common closed interval with strictly positive lower endpoint is
equivalent to inclusive pointwise bounds with a common positive lower bound. -/
theorem hasPositiveIntervalBounds_iff (L : ℕ → NNReal) :
    HasPositiveIntervalBounds L ↔
      ∃ lower upper : NNReal, 0 < lower ∧ ∀ k, lower ≤ L k ∧ L k ≤ upper := by
  -- Keep the interval endpoints and express containment at each index.
  simp only [HasPositiveIntervalBounds, Set.range_subset_iff, Set.mem_Icc]

/-- A nonnegative real modulus above a strictly positive floor stays positive when
coerced to `ℝ` and multiplied by a positive real coefficient. -/
theorem mul_coe_pos_of_pos_le (lower modulus : NNReal) (γ : ℝ)
    (hLower : 0 < lower) (hModulus : lower ≤ modulus) (hγ : 0 < γ) :
    0 < γ * (modulus : ℝ) := by
  -- Positivity passes from the floor to the modulus and then to the coefficient.
  exact mul_pos hγ (NNReal.coe_pos.mpr (hLower.trans_le hModulus))

/-- The infimum of a nonempty range of nonnegative real moduli floored by `μ`
is at least `μ`. -/
theorem le_sInf_range_max {ι : Type*} [Nonempty ι] (L : ι → NNReal)
    (μ : NNReal) :
    μ ≤ sInf (Set.range (fun i ↦ max (L i) μ)) := by
  -- The floor is a lower bound for every element of the nonempty range.
  exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun _ ↦ le_max_right _ _)

/-- A sequence of nonnegative reals has positive interval bounds if it has a
positive pointwise lower bound and its range is bounded above. -/
theorem HasPositiveIntervalBounds.of_pos_le_of_bddAbove (sampled : ℕ → NNReal) (lower : NNReal)
    (hPositive : 0 < lower) (hLower : ∀ k, lower ≤ sampled k)
    (hUpper : BddAbove (Set.range sampled)) : HasPositiveIntervalBounds sampled := by
  -- Combine the supplied lower bound with a witness for the upper bound on the range.
  obtain ⟨upper, hBound⟩ := hUpper
  exact (hasPositiveIntervalBounds_iff sampled).mpr
    ⟨lower, upper, hPositive, fun k ↦ ⟨hLower k, hBound (Set.mem_range_self k)⟩⟩

end NNReal
