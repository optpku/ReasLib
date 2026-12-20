/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The modified Bessel function of order zero

`ProbabilityTheory.modifiedBesselI0` defines the real function
`I₀` by the power series with terms `(t / 2)^(2 * k) / (k!)²`.
The defining expansion is also available under the scoped notation
`I₀`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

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
