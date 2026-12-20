/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Pi
public import ReasLib.Optimization.MixedInteger

/-! The continuous infinite relaxation and its valid and minimal coefficient functions. -/

public section

variable {q : ℕ}

open scoped IntegerVectorNotation

/-- Interpret a finitely supported nonnegative coefficient family on `ℝ^q` as a real-valued
family by coercing each coefficient to `ℝ`. -/
noncomputable abbrev nnreal_assignment_to_real_assignment
    (y : (Fin q → ℝ) →₀ NNReal) : (Fin q → ℝ) →₀ ℝ :=
  Finsupp.mapRange (fun a : NNReal ↦ (a : ℝ)) (by simp) y

/-- Evaluating the real-valued assignment at `r` gives the original coefficient at `r`
coerced to `ℝ`. -/
@[simp] theorem nnreal_assignment_to_real_assignment_apply
    (y : (Fin q → ℝ) →₀ NNReal) (r : Fin q → ℝ) :
    nnreal_assignment_to_real_assignment y r = y r := by
  simp [nnreal_assignment_to_real_assignment]

/-- The shifted weighted vector sum associated to a finitely supported nonnegative family. -/
@[expose] def continuous_infinite_balance
    (f : Fin q → ℝ) (y : (Fin q → ℝ) →₀ NNReal) : Fin q → ℝ :=
  f + y.sum (fun r a ↦ (a : ℝ) • r)

/-- `continuous_infinite_balance f y` is the coordinatewise sum
`f_i + ∑_r y_r r_i`. -/
@[simp] theorem continuous_infinite_balance_apply
    (f : Fin q → ℝ) (y : (Fin q → ℝ) →₀ NNReal) (i : Fin q) :
    continuous_infinite_balance f y i = f i + y.sum (fun r a ↦ a * r i) := by
  rw [continuous_infinite_balance, Pi.add_apply, Finsupp.sum_apply']
  simp [Pi.smul_apply, smul_eq_mul]

/-- A finitely supported nonnegative coefficient family is feasible for the continuous infinite
relaxation when its weighted sum with `f` lands in the embedded lattice `ℤ^q ⊆ ℝ^q`. -/
class IsContinuousInfiniteRelaxationFeasible
    (f : Fin q → ℝ) (y : (Fin q → ℝ) →₀ NNReal) : Prop where
  /-- The weighted balance equation for a feasible assignment lands in the embedded lattice. -/
  lattice_balance : continuous_infinite_balance f y ∈ ℤ^q

namespace IsContinuousInfiniteRelaxationFeasible

/-- A feasible point has lattice-valued shifted balance in the canonical vector form. -/
theorem balance_mem_integerVectors {f : Fin q → ℝ} {y : (Fin q → ℝ) →₀ NNReal}
    (hy : IsContinuousInfiniteRelaxationFeasible f y) :
    continuous_infinite_balance f y ∈ ℤ^q :=
  hy.lattice_balance

end IsContinuousInfiniteRelaxationFeasible

/-- The feasible set `R_f` of the continuous infinite relaxation
consists of the finitely supported nonnegative coefficient families `y` on `ℝ^q`, encoded as
`NNReal` assignments, such that `f + ∑ r, r * y_r` belongs to the embedded lattice
`ℤ^q ⊆ ℝ^q`. -/
@[expose] def continuous_infinite_relaxation_feasible_set
    (f : Fin q → ℝ) : Set ((Fin q → ℝ) →₀ NNReal) :=
  IsContinuousInfiniteRelaxationFeasible f

/-- Membership in `continuous_infinite_relaxation_feasible_set f` is exactly the lattice-balance
condition, since nonnegativity is carried by the `NNReal` assignment type. -/
theorem mem_continuous_infinite_relaxation_feasible_set_iff
    {f : Fin q → ℝ} {y : (Fin q → ℝ) →₀ NNReal} :
    y ∈ continuous_infinite_relaxation_feasible_set f ↔
      continuous_infinite_balance f y ∈ ℤ^q := by
  constructor
  · intro hy
    exact hy.lattice_balance
  · intro hlattice
    exact ⟨hlattice⟩

/-- A function `ψ : ℝ^q → ℝ` is valid for `R_f` when the inequality
`∑ r, ψ(r) y_r ≥ 1` holds for every feasible point `y ∈ R_f`. -/
class IsValidFunctionForContinuousInfiniteRelaxation
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ) : Prop where
  /-- Every feasible point of `R_f` satisfies the cut inequality defined by `ψ`. -/
  one_le {y : (Fin q → ℝ) →₀ NNReal} (hy : IsContinuousInfiniteRelaxationFeasible f y) :
    1 ≤ y.sum (fun r a ↦ ψ r * a)

/-- A valid function satisfies the defining inequality on every feasible point of `R_f`. -/
theorem continuous_infinite_valid_function_one_le {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    {y : (Fin q → ℝ) →₀ NNReal} (hy : y ∈ continuous_infinite_relaxation_feasible_set f) :
    1 ≤ y.sum (fun r a ↦ ψ r * a) :=
  hψ.one_le hy

/-- A valid function `ψ` for `R_f` is minimal when every valid
function for `R_f` that is pointwise below `ψ` is equal to `ψ`. -/
class IsMinimalValidFunctionForContinuousInfiniteRelaxation
    (f : outParam (Fin q → ℝ)) (ψ : (Fin q → ℝ) → ℝ) : Prop
    extends IsValidFunctionForContinuousInfiniteRelaxation f ψ where
  /-- Any valid function for `R_f` lying pointwise below `ψ` coincides with `ψ`. -/
  eq_of_le {ψ' : (Fin q → ℝ) → ℝ}
      (hψ' : IsValidFunctionForContinuousInfiniteRelaxation f ψ')
      (hle : ∀ r : Fin q → ℝ, ψ' r ≤ ψ r) :
      ψ' = ψ

/-- A minimal valid function for `R_f` is, in particular, a valid function for `R_f`. -/
theorem continuous_infinite_minimal_valid_function_to_valid_function
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    [hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ] :
    IsValidFunctionForContinuousInfiniteRelaxation f ψ :=
  inferInstance

/-- A minimal valid function is determined among valid functions by pointwise domination. -/
theorem continuous_infinite_minimal_valid_function_eq_of_le {f : Fin q → ℝ}
    {ψ ψ' : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ)
    (hψ' : IsValidFunctionForContinuousInfiniteRelaxation f ψ')
    (hle : ∀ r : Fin q → ℝ, ψ' r ≤ ψ r) :
    ψ' = ψ :=
  hψ.eq_of_le hψ' hle
