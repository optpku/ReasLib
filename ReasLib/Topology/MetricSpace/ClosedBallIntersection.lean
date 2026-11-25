module

public import Mathlib.Analysis.Normed.Group.Basic

public section

namespace Set

universe u

/-- Restrict a set to the closed ball of radius `ρ` about `x0`, retaining precisely the
points of the set at distance at most `ρ` from `x0`. -/
@[expose] noncomputable def interClosedBall {E : Type u} [PseudoMetricSpace E]
    (s : Set E) (x0 : E) (ρ : ℝ) : Set E :=
  s ∩ Metric.closedBall x0 ρ

/-- Membership in the intersection with a closed ball is membership in the original set
together with the bound `dist x x0 ≤ ρ`. -/
theorem mem_interClosedBall_iff_dist {E : Type u} [PseudoMetricSpace E]
    {s : Set E} {x0 x : E} {ρ : ℝ} :
    x ∈ s.interClosedBall x0 ρ ↔ x ∈ s ∧ dist x x0 ≤ ρ := by
  simp only [interClosedBall, Set.mem_inter_iff, Metric.mem_closedBall]

/-- In a seminormed additive commutative group, membership in the intersection with a closed
ball is membership in the original set together with the bound `‖x - x0‖ ≤ ρ`. -/
theorem mem_interClosedBall_iff_norm {E : Type u} [SeminormedAddCommGroup E]
    {s : Set E} {x0 x : E} {ρ : ℝ} :
    x ∈ s.interClosedBall x0 ρ ↔ x ∈ s ∧ ‖x - x0‖ ≤ ρ := by
  simpa only [dist_eq_norm] using
    (mem_interClosedBall_iff_dist :
      x ∈ s.interClosedBall x0 ρ ↔ x ∈ s ∧ dist x x0 ≤ ρ)

end Set
