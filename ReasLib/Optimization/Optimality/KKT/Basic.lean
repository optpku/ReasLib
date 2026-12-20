/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Karush–Kuhn–Tucker multiplier certificates

`KKT.IsMultiplier` records the gradient stationarity equation for
inequalities written as `0 ≤ c i f`. It also records nonnegative
multipliers, feasibility of the candidate point, and complementary
slackness for each constraint. The certificate has a constructor and
an equivalent formulation as a conjunction of these four conditions.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*
  (2002), Chapter 9.
-/

public section

noncomputable section

open scoped BigOperators

namespace KKT

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type v} [Fintype ι]

/-- The Karush-Kuhn-Tucker conditions for `J`, `c`, `f`, and multipliers `μ`
for the nonnegative constraints `0 ≤ c i f` consist of stationarity, dual
nonnegativity, primal feasibility, and complementarity. -/
structure IsMultiplier (J : H → ℝ) (c : ι → H → ℝ) (f : H) (μ : ι → ℝ) : Prop where
  stationarity : gradient J f = ∑ i, μ i • gradient (c i) f
  dualNonneg : ∀ i, 0 ≤ μ i
  primalFeasible : ∀ i, 0 ≤ c i f
  complementarity : ∀ i, μ i * c i f = 0

/-- Build a KKT multiplier certificate from the four defining clauses. -/
def ofConditions
    {J : H → ℝ} {c : ι → H → ℝ} {f : H} {μ : ι → ℝ}
    (hStationarity : gradient J f = ∑ i, μ i • gradient (c i) f)
    (hDualNonneg : ∀ i, 0 ≤ μ i)
    (hPrimalFeasible : ∀ i, 0 ≤ c i f)
    (hComplementarity : ∀ i, μ i * c i f = 0) :
    IsMultiplier J c f μ where
  stationarity := hStationarity
  dualNonneg := hDualNonneg
  primalFeasible := hPrimalFeasible
  complementarity := hComplementarity

/-- A KKT multiplier certificate is equivalent to stationarity, dual nonnegativity,
feasibility of the nonnegative constraints, and complementarity. -/
theorem isMultiplier_iff (J : H → ℝ) (c : ι → H → ℝ) (f : H) (μ : ι → ℝ) :
    IsMultiplier J c f μ ↔
      gradient J f = ∑ i, μ i • gradient (c i) f ∧
        (∀ i, 0 ≤ μ i) ∧
        (∀ i, 0 ≤ c i f) ∧
        ∀ i, μ i * c i f = 0 := by
  constructor
  · intro h
    exact ⟨h.stationarity, h.dualNonneg, h.primalFeasible, h.complementarity⟩
  · rintro ⟨hStationarity, hDualNonneg, hPrimalFeasible, hComplementarity⟩
    exact ofConditions hStationarity hDualNonneg hPrimalFeasible hComplementarity

end KKT
