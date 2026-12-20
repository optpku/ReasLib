/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Sublinear.TranslatedSublevel
public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation
public import ReasLib.Optimization.IntegerProgramming.LatticeFree.Nonnegative
import ReasLib.Analysis.Convex.Sublinear.Finsupp

/-!
# Nonnegative infinite relaxation

Feasible assignments are finitely supported nonnegative weights on directions in
`ℝ^q` whose weighted sum, translated by `f`, is a nonnegative integer vector.
These assignments are feasible for the continuous infinite relaxation with integer
balance. A sublinear function gives a valid cut with right-hand side one if the
interior of its translated unit sublevel set contains no nonnegative integer vector.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

namespace NonnegativeInfiniteModel

variable {q : ℕ}

/-- The feasible assignments are the finitely supported nonnegative families whose shifted
balance with `f` lies in `ℤ_+^q`. -/
@[expose] def feasibleSet (f : Fin q → ℝ) : Set ((Fin q → ℝ) →₀ NNReal) :=
  {y | continuous_infinite_balance f y ∈ nonnegativeIntegerVectors q}

/-- Membership in `feasibleSet f` is exactly the `ℤ_+^q` balance condition. -/
theorem mem_feasibleSet_iff {f : Fin q → ℝ} {y : (Fin q → ℝ) →₀ NNReal} :
    y ∈ feasibleSet f ↔
      continuous_infinite_balance f y ∈ nonnegativeIntegerVectors q := by
  -- This is the defining set-membership condition.
  rfl

/-- A function is valid for the nonnegative infinite model when its cut inequality holds for
every feasible finitely supported assignment. -/
@[expose] def validFor (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ {y : (Fin q → ℝ) →₀ NNReal},
    y ∈ feasibleSet f → 1 ≤ y.sum (fun r a ↦ ψ r * (a : ℝ))

/-- A valid function gives its defining cut inequality on every feasible assignment. -/
theorem validFor_one_le
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ} {y : (Fin q → ℝ) →₀ NNReal}
    (hψ : validFor f ψ) (hy : y ∈ feasibleSet f) :
    1 ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
  -- Apply the defining validity predicate at the given feasible assignment.
  exact hψ hy

/-- Every nonnegative-integer feasible assignment is feasible for the continuous
infinite relaxation with balance in `ℤ^q`. -/
theorem feasibleSet_subset_continuous {f : Fin q → ℝ} :
    feasibleSet f ⊆ continuous_infinite_relaxation_feasible_set f := by
  intro y hy
  -- Forget only the nonnegativity half of the `ℤ_+^q` balance condition.
  rw [mem_continuous_infinite_relaxation_feasible_set_iff]
  exact nonnegativeIntegerVectors_subset_integerVectors ((mem_feasibleSet_iff).1 hy)

/-- If `ψ : ℝ^q → ℝ` is sublinear and
`B_ψ = {x ∈ ℝ^q | ψ (x - f) ≤ 1}` is `ℤ_+^q`-free, then `ψ` is valid for the
nonnegative infinite model with right-hand side `f`. -/
theorem validOfSublinear
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ)
    (hψ : Function.Sublinear ψ)
    (hfree : is_nonnegative_integer_free (Function.shiftedUnitSublevelSet f ψ)) :
    validFor f ψ := by
  intro y hy
  -- A violated cut would put the nonnegative integer balance in the strict sublevel set.
  by_contra hcut
  let z : Fin q → ℝ := continuous_infinite_balance f y
  have hz_nonnegative : z ∈ nonnegativeIntegerVectors q := (mem_feasibleSet_iff).1 hy
  have hz_shift :
      z - f = y.sum (fun r a ↦ (a : ℝ) • r) := by
    -- Subtracting the right-hand side removes the translation term from the balance.
    ext i
    simp [z, continuous_infinite_balance]
  have hz_le :
      ψ (z - f) ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
    rw [hz_shift]
    exact Function.Sublinear.map_finsupp_sum_le hψ y
  have hz_lt : ψ (z - f) < 1 := by
    exact lt_of_le_of_lt hz_le (lt_of_not_ge hcut)
  have hz_interior : z ∈ interior (Function.shiftedUnitSublevelSet f ψ) :=
    (hψ.mem_interior_shiftedUnitSublevelSet_iff).2 hz_lt
  exact (is_nonnegative_integer_free.not_mem_interior hfree hz_nonnegative) hz_interior

end NonnegativeInfiniteModel
