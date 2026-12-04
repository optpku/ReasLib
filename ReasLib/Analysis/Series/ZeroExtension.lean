module

public import ReasLib.Data.Int.ZeroExtension
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

/-!
# Zero extension of summable sequences

A summable integer-indexed series supported on the nonnegative integers
has the same sum as its restriction to the natural numbers. Conversely,
zero extension of a summable natural-number sequence in a normed
additive commutative group is summable on the integers and preserves its
sum. Both statements use the decomposition of the integers into
nonnegative and strictly negative indices.
-/

public section

open scoped BigOperators

namespace Int

/-- A summable integer series supported at nonnegative indices has the same total
as its restriction to the natural numbers. -/
theorem tsum_eq_nat_of_negSucc_eq_zero {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    [T2Space A] {F : ℤ → A} (hF : Summable F)
    (hneg : ∀ k : ℕ, F (-(k + 1 : ℤ)) = 0) :
    (∑' k : ℤ, F k) = ∑' k : ℕ, F k := by
  rw [← tsum_nat_add_neg_add_one hF]
  apply tsum_congr
  intro k
  rw [hneg, add_zero]

end Int

namespace ADMM.UnitCircle.Supply

/-- Zero extension preserves summability and its total exactly. -/
theorem summable_extendZero {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} (hx : Summable x) : Summable (extendZero x) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [extendZero_nat] using hx
  · simp only [extendZero_negSucc]
    exact summable_zero

/-- The integer sum of a zero-extended summable sequence equals its natural sum. -/
theorem tsum_extendZero {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} (hx : Summable x) : (∑' k : ℤ, extendZero x k) = ∑' k, x k := by
  rw [tsum_of_nat_of_neg_add_one]
  · simp only [extendZero_nat, extendZero_negSucc, tsum_zero, add_zero]
  · simpa only [extendZero_nat] using hx
  · simp only [extendZero_negSucc]
    exact summable_zero

end ADMM.UnitCircle.Supply
