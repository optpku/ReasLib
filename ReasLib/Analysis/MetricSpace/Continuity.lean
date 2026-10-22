module

public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace Metric

/-- For a function evaluated against its value at the base point, the epsilon-delta
condition is equivalent to the condition restricted to positive distances. -/
lemma epsDelta_self_iff_punctured
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      dist x x0 < δ → dist (f x) (f x0) < ε) ↔
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε) := by
  constructor
  · intro h ε ε_pos
    rcases h ε ε_pos with ⟨δ, δ_pos, hδ⟩
    refine ⟨δ, δ_pos, ?_⟩
    intro x hx
    exact hδ x hx.2
  · intro h ε ε_pos
    rcases h ε ε_pos with ⟨δ, δ_pos, hδ⟩
    refine ⟨δ, δ_pos, ?_⟩
    intro x hx
    by_cases hx0 : x = x0
    · subst hx0
      simpa [dist_self] using ε_pos
    · have hx_pos : 0 < dist x x0 := dist_pos.2 hx0
      exact hδ x ⟨hx_pos, hx⟩

/-- A function between metric spaces is continuous at a point exactly when its
epsilon-delta condition holds at positive distances from that point. -/
lemma continuousAt_iff_punctured
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε := by
  simpa using
    (Metric.continuousAt_iff (f := f) (a := x0)).trans
      (epsDelta_self_iff_punctured (f := f) (x0 := x0))

end Metric

namespace Real

/-- A property holding eventually in a punctured neighborhood of a real point holds
at every point with positive absolute distance smaller than some positive radius. -/
theorem exists_pos_radius_of_eventually_nhdsNE
    (x₀ : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), P y) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → P y := by
  rcases (Metric.mem_nhdsWithin_iff.mp hP) with ⟨c, hc_pos, hc_subset⟩
  refine ⟨c, hc_pos, ?_⟩
  intro y hy
  rcases hy with ⟨hy_pos, hy_lt⟩
  have hy_ball : y ∈ Metric.ball x₀ c := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_sub_comm] using hy_lt
  have hy_ne : y ≠ x₀ := by
    exact sub_ne_zero.mp (abs_pos.mp hy_pos)
  have hy_punctured : y ∈ ({x₀} : Set ℝ)ᶜ := by
    simp [hy_ne]
  exact hc_subset ⟨hy_ball, hy_punctured⟩

end Real

end
