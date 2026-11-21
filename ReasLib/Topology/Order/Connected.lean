module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Connected.Basic

public section

/-- A nonempty subset of the real line is connected exactly when it is order-connected or a singleton. -/
theorem Real.isConnected_iff_interval_or_singleton {S : Set ℝ} (hS : S.Nonempty) :
    IsConnected S ↔ Set.OrdConnected S ∨ ∃ x : ℝ, S = ({x} : Set ℝ) := by
  constructor
  · intro h
    have hpre : IsPreconnected S := h.isPreconnected
    have hOC : Set.OrdConnected S := (isPreconnected_iff_ordConnected).1 hpre
    exact Or.inl hOC
  · intro h
    rcases h with hOC | ⟨x, rfl⟩
    · have hpre : IsPreconnected S := (isPreconnected_iff_ordConnected).2 hOC
      exact ⟨hS, hpre⟩
    · simpa using (isConnected_singleton (x := x))

