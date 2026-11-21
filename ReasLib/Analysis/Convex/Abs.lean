module

public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.OrderClosed

public section

namespace Real

/-- The absolute value function is convex on the whole real line. -/
theorem convexOn_abs : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
  (convexOn_univ_norm : ConvexOn ℝ Set.univ (fun x : ℝ ↦ ‖x‖)).congr
    (fun x _ ↦ Real.norm_eq_abs x)

/-- The epigraph of the absolute value function is closed in the real plane. -/
theorem isClosed_abs_epigraph : IsClosed {p : ℝ × ℝ | |p.1| ≤ p.2} := by
  simpa using IsClosed.epigraph isClosed_univ continuous_abs.continuousOn

/-- The epigraph of the absolute value function is the intersection of the two closed
half-spaces given by `t ≥ x` and `t ≥ -x` in the real plane. -/
theorem abs_epigraph_eq_inter_halfspaces :
    {p : ℝ × ℝ | |p.1| ≤ p.2} = {p : ℝ × ℝ | p.2 ≥ p.1} ∩ {p : ℝ × ℝ | p.2 ≥ -p.1} := by
  ext p
  simpa only [Set.mem_setOf_eq, Set.mem_inter_iff] using
    (abs_le' : |p.1| ≤ p.2 ↔ p.1 ≤ p.2 ∧ -p.1 ≤ p.2)

end Real
