module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Bounds.Defs

public section

universe u v

namespace ReasLib.Optimization

/-- If `Δ` is a least upper bound of the range of real payoff gaps
`v ↦ f (x v) v - f xStatic v` between a decision rule and a fixed strategy, then every
scenario's payoff gap is at most `Δ`. This worst-case bound needs no probability
distribution on the scenarios. -/
theorem static_comparison_gap_le_of_isLUB {Scenario : Type u} {Decision : Type v}
    (f : Decision → Scenario → ℝ)
    (x : Scenario → Decision)
    (xStatic : Decision)
    {Δ : ℝ}
    (hΔ : IsLUB (Set.range fun v : Scenario ↦ f (x v) v - f xStatic v) Δ)
    (u : Scenario) :
    f (x u) u - f xStatic u ≤ Δ :=
  hΔ.1 <| Set.mem_range_self u

end ReasLib.Optimization
