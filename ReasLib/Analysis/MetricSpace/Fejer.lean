module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/-- A sequence `x` is Fejér monotone with respect to `S` if, for every `y ∈ S`, the distance
from `x (k + 1)` to `y` is at most the distance from `x k` to `y` for every natural index `k`. -/
def IsFejerMonotoneWithRespectTo (x : ℕ → α) (S : Set α) : Prop :=
  ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y

/-- The Fejér monotonicity condition is equivalent to saying that, for each `y ∈ S`, the distance
profile `k ↦ dist (x k) y` is antitone. -/
theorem isFejerMonotoneWithRespectTo_iff_antitone_dist
    (x : ℕ → α) (S : Set α) :
    IsFejerMonotoneWithRespectTo x S ↔
      ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y) := by
  constructor
  · intro hFejer y hyS
    -- For a fixed point `y ∈ S`, the one-step inequality makes the distance profile
    -- nonincreasing along successors, so mathlib upgrades it to an antitone sequence on `ℕ`.
    refine antitone_nat_of_succ_le ?_
    intro k
    exact hFejer y hyS k
  · intro hAntitone y hyS k
    -- Evaluating antitonicity at the successor relation recovers the displayed Fejér inequality.
    exact hAntitone y hyS (Nat.le_succ k)

end
