module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Set.Image

public section

namespace NNReal

/-- A sequence of nonnegative reals lies in one closed interval with a strictly positive
lower endpoint. -/
@[expose] def HasPositiveUniformBounds (L : ℕ → NNReal) : Prop :=
  ∃ lower upper : NNReal, 0 < lower ∧ Set.range L ⊆ Set.Icc lower upper

/-- Containment in a common interval with positive lower endpoint is equivalent to
pointwise bounds at every index with the same endpoints. -/
theorem hasPositiveUniformBounds_iff (L : ℕ → NNReal) :
    HasPositiveUniformBounds L ↔
      ∃ lower upper : NNReal, 0 < lower ∧ ∀ k, lower ≤ L k ∧ L k ≤ upper := by
  simp only [HasPositiveUniformBounds, Set.range_subset_iff, Set.mem_Icc]

end NNReal
