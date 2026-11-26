module

public import Mathlib.Data.Set.Defs

public section

universe u

namespace Function

/-- A sequence `z` is a trajectory of `step` if each term after the first is an allowed
successor of the preceding term. -/
@[expose] def IsTrajectory {X : Type u} (step : X → Set X) (z : Nat → X) : Prop :=
  ∀ k : Nat, z (Nat.succ k) ∈ step (z k)

/-- A sequence is a trajectory of a set-valued map exactly when each successor term
belongs to the map's value at the preceding term. -/
theorem isTrajectory_iff {X : Type u} (step : X → Set X) (z : Nat → X) :
    IsTrajectory step z ↔ ∀ k : Nat, z (Nat.succ k) ∈ step (z k) := by
  -- Unfolding `IsTrajectory` gives the same successor rule on both sides.
  exact Iff.rfl

/-- Along a trajectory `z` of `step`, the term at index `k + 1` belongs to the allowed
successor set of the term at index `k`. -/
theorem IsTrajectory.step {X : Type u} {step : X → Set X} {z : Nat → X}
    (h : IsTrajectory step z) (k : Nat) : z (Nat.succ k) ∈ step (z k) :=
  h k

end Function

end
