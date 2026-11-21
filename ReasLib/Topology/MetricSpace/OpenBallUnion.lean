module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public section

universe u

namespace Metric

variable {Ω : Type u} [PseudoMetricSpace Ω] {s : Set Ω}

/-- A set in a pseudometric space is open exactly when it is a union of open balls of strictly
positive radius. This is a union formulation of `Metric.isOpen_iff`. -/
theorem isOpen_iff_exists_biUnion_ball :
    IsOpen s ↔ ∃ F : Set (Ω × ℝ), (∀ p ∈ F, 0 < p.2) ∧ s = ⋃ p ∈ F, Metric.ball p.1 p.2 := by
  constructor
  · intro hs
    let F : Set (Ω × ℝ) := {p | p.1 ∈ s ∧ 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ s}
    refine ⟨F, ?_, ?_⟩
    · intro p hp
      exact hp.2.1
    · ext x
      constructor
      · intro hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
        have hpF : (x, r) ∈ F := ⟨hx, hr, hball⟩
        exact Set.mem_biUnion hpF (Metric.mem_ball_self hr)
      · intro hx
        rw [Set.mem_iUnion] at hx
        rcases hx with ⟨p, hx⟩
        rw [Set.mem_iUnion] at hx
        rcases hx with ⟨hpF, hxp⟩
        exact hpF.2.2 hxp
  · rintro ⟨F, hFpos, rfl⟩
    exact isOpen_biUnion fun p hp ↦ Metric.isOpen_ball

end Metric
