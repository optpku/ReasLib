module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.OrderClosed

public section

namespace Real

/-- The absolute value function is convex on the whole real line. -/
theorem convexOn_abs : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
  (convexOn_univ_norm : ConvexOn ℝ Set.univ (fun x : ℝ ↦ ‖x‖)).congr
    (fun x _ ↦ Real.norm_eq_abs x)

/-- For a real exponent `p ≥ 1`, the absolute power `x ↦ |x| ^ p` is convex on
the whole real line. -/
theorem convexOn_abs_rpow (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) := by
  have hrange_abs : (fun x : ℝ ↦ |x|) '' Set.univ = Set.Ici (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact abs_nonneg y
    · intro hx
      exact ⟨x, Set.mem_univ x, abs_of_nonneg hx⟩
  have hrpow : ConvexOn ℝ ((fun x : ℝ ↦ |x|) '' Set.univ) (fun x : ℝ ↦ x ^ p) := by
    rw [hrange_abs]
    exact convexOn_rpow hp
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ p) ((fun x : ℝ ↦ |x|) '' Set.univ) := by
    rw [hrange_abs]
    exact Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hp)
  exact hrpow.comp Real.convexOn_abs hmono

/-- The epigraph of the absolute value function is closed in the real plane. -/
theorem isClosed_abs_epigraph : IsClosed {p : ℝ × ℝ | |p.1| ≤ p.2} := by
  simpa using IsClosed.epigraph isClosed_univ continuous_abs.continuousOn

/-- The epigraph of the absolute value function is the intersection of the two closed
half-spaces given by `t ≥ x` and `t ≥ -x` in the real plane. -/
theorem abs_epigraph_eq_inter_halfspaces :
    {p : ℝ × ℝ | |p.1| ≤ p.2} = {p : ℝ × ℝ | p.2 ≥ p.1} ∩ {p : ℝ × ℝ | p.2 ≥ -p.1} := by
  ext p
  simpa only [Set.mem_ofPred_eq, Set.mem_inter_iff] using
    (abs_le' : |p.1| ≤ p.2 ↔ p.1 ≤ p.2 ∧ -p.1 ≤ p.2)

end Real
