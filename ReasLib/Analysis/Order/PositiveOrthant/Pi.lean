module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs

public section

namespace PoissonLikelihood

universe u

/-- The positive orthant in the real coordinate space `ι → ℝ` over an arbitrary index type. -/
@[expose]
def positiveOrthant (ι : Type u) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))

/-- Membership in `positiveOrthant ι` means that every coordinate is strictly positive. -/
theorem mem_positiveOrthant_iff {ι : Type u} (lambda : ι → ℝ) :
    lambda ∈ positiveOrthant ι ↔ ∀ i, 0 < lambda i := by
  simp [positiveOrthant]

end PoissonLikelihood
