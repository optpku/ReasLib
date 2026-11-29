module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public section

namespace ProbabilityTheory

/-- The modified Bessel function `I₀`, introduced through its standard power series. -/
@[expose] noncomputable def modifiedBesselI0 (t : ℝ) : ℝ :=
  ∑' k, (t / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ (2 : ℕ))

scoped[ProbabilityTheory] notation "I₀" => modifiedBesselI0

/-- The defining power-series expansion of `I₀`. -/
theorem modifiedBesselI0_eq_tsum (t : ℝ) :
    I₀ t =
      ∑' k, (t / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ (2 : ℕ)) := rfl

end ProbabilityTheory
