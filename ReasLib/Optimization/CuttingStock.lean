/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Bounds.Basic

/-!
# Pricing cutting stock patterns

The pricing objective is the dot product of a real dual vector with a
natural-valued cutting pattern. Dual feasibility requires every available
pattern to have value at most one. A pattern attaining a greatest value above
one gives a most violated dual constraint.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 2.3.
-/

open scoped BigOperators

public section

namespace CuttingStockColumnGeneration

variable {m : ℕ}

/-- The pricing objective at a dual vector `u` is the finite weighted sum of its values by a natural-valued pattern `s`. -/
def pricing_objective
    (u : Fin m → ℝ) (s : Fin m → ℕ) : ℝ :=
  ∑ i, u i * (s i : ℝ)

/-- The set of pricing objective values attained by the finite pattern family `S` under dual vector `u`. -/
def pricing_objective_values
    (S : Finset (Fin m → ℕ)) (u : Fin m → ℝ) : Set ℝ :=
  pricing_objective u '' (S : Set (Fin m → ℕ))

/-- Membership in `pricing_objective_values S u` is equivalent to attainment by a pattern in `S`. -/
@[simp] theorem mem_pricing_objective_values_iff
    {S : Finset (Fin m → ℕ)} {u : Fin m → ℝ} {r : ℝ} :
    r ∈ pricing_objective_values S u ↔
      ∃ s : Fin m → ℕ, s ∈ S ∧ pricing_objective u s = r :=
  Iff.rfl

/-- Full pricing-inequality feasibility on a finite pattern family. -/
def pricing_dual_feasible
    (S : Finset (Fin m → ℕ)) (u : Fin m → ℝ) : Prop :=
  ∀ s ∈ S, pricing_objective u s ≤ 1

/-- Unfolding characterization of pricing-dual feasibility. -/
@[simp] theorem pricing_dual_feasible_iff
    {S : Finset (Fin m → ℕ)} {u : Fin m → ℝ} :
    pricing_dual_feasible S u ↔
      ∀ s ∈ S, pricing_objective u s ≤ 1 :=
  Iff.rfl

/-- Pricing-dual feasibility is equivalent to one being an upper bound of the attained pricing values. -/
theorem pricing_dual_feasible_iff_one_mem_upperBounds_pricing_objective_values
    {S : Finset (Fin m → ℕ)} {u : Fin m → ℝ} :
    pricing_dual_feasible S u ↔
      1 ∈ upperBounds (pricing_objective_values S u) := by
  constructor
  · intro hDual r hr
    rcases (mem_pricing_objective_values_iff).mp hr with ⟨s, hs, rfl⟩
    exact hDual s hs
  · intro hUpper s hs
    exact hUpper <| (mem_pricing_objective_values_iff).2 ⟨s, hs, rfl⟩

/-- A greatest attained pricing value bounds the objective on every pattern in the family. -/
theorem pricing_objective_le_of_isGreatest
    {S : Finset (Fin m → ℕ)} {u : Fin m → ℝ} {sStar s : Fin m → ℕ}
    (hmax : IsGreatest (pricing_objective_values S u) (pricing_objective u sStar))
    (hs : s ∈ S) :
    pricing_objective u s ≤ pricing_objective u sStar := by
  exact hmax.2 <| (mem_pricing_objective_values_iff).2 ⟨s, hs, rfl⟩

/-- A greatest attained pricing value above one certifies pricing-dual infeasibility. -/
theorem not_pricing_dual_feasible_of_isGreatest_gt_one
    {S : Finset (Fin m → ℕ)} {u : Fin m → ℝ} {sStar : Fin m → ℕ}
    (hmax : IsGreatest (pricing_objective_values S u) (pricing_objective u sStar))
    (hviol : 1 < pricing_objective u sStar) :
    ¬ pricing_dual_feasible S u := by
  intro hDual
  have hUpper :
      1 ∈ upperBounds (pricing_objective_values S u) :=
    (pricing_dual_feasible_iff_one_mem_upperBounds_pricing_objective_values).mp hDual
  exact (not_le_of_gt hviol) (hUpper hmax.1)

/-- The most-violated pricing pattern yields infeasibility and bounds all other pattern values. -/
theorem mostViolatedConstraint_spec
    {S : Finset (Fin m → ℕ)} {u : Fin m → ℝ} {sStar : Fin m → ℕ}
    (hmax : IsGreatest (pricing_objective_values S u) (pricing_objective u sStar))
    (hviol : 1 < pricing_objective u sStar) :
    ¬ pricing_dual_feasible S u ∧
      ∀ s ∈ S, pricing_objective u s ≤ pricing_objective u sStar := by
  constructor
  · exact not_pricing_dual_feasible_of_isGreatest_gt_one hmax hviol
  · intro s hs
    exact pricing_objective_le_of_isGreatest hmax hs

end CuttingStockColumnGeneration
