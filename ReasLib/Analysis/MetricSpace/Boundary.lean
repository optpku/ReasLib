module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace Metric

/-- A point lies in the frontier of a set exactly when every positive-radius open ball
around it meets both the set and its complement. -/
theorem mem_frontier_iff_ball_intersects {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ frontier A ↔
      ∀ δ > 0,
        (ball x δ ∩ A).Nonempty ∧ (ball x δ ∩ Aᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · intro hx δ hδ
    rcases Metric.mem_closure_iff.mp hx.1 δ hδ with ⟨y, hy, hxy⟩
    rcases Metric.mem_closure_iff.mp hx.2 δ hδ with ⟨z, hz, hxz⟩
    exact ⟨⟨y, mem_ball'.2 hxy, hy⟩, ⟨z, mem_ball'.2 hxz, hz⟩⟩
  · intro h
    constructor
    · apply Metric.mem_closure_iff.mpr
      intro δ hδ
      rcases (h δ hδ).1 with ⟨y, hy, hyA⟩
      exact ⟨y, hyA, mem_ball'.1 hy⟩
    · apply Metric.mem_closure_iff.mpr
      intro δ hδ
      rcases (h δ hδ).2 with ⟨y, hy, hyA⟩
      exact ⟨y, hyA, mem_ball'.1 hy⟩

end Metric
