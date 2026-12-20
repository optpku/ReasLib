/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Image
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Values of linear maximization problems

The linear objective values on a feasible set are the image under the
dot product with the objective vector. An optimal point belongs to
the set and attains the greatest value, which then equals the real
conditional supremum. The module also defines a `WithBot ℝ` version of
the value, supplies bounds on subsets from attained optima, and proves
monotonicity under inclusion when the larger objective image is
bounded above.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.5.
-/

public section

open scoped Matrix

variable {n : ℕ}

/-- The objective values `c ⬝ᵥ x` attained on the feasible region `P`. -/
@[expose] def linear_objective_values
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ) : Set ℝ :=
  (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) '' P

/-- The real conditional supremum of the objective values `c ⬝ᵥ x` on `P`. It is zero
when the objective image is empty or unbounded above. -/
@[expose] noncomputable def linear_objective_value
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ) : ℝ :=
  sSup (linear_objective_values P c)

/-- `IsNodeOptimalPoint P c x` means that `x` is feasible for the node LP with feasible set `P`
and attains the maximum of the linear objective `c ⬝ᵥ x` over `P`. -/
@[expose] def IsNodeOptimalPoint
    (P : Set (Fin n → ℝ))
    (c x : Fin n → ℝ) : Prop :=
  x ∈ P ∧ ∀ ⦃y : Fin n → ℝ⦄, y ∈ P → c ⬝ᵥ y ≤ c ⬝ᵥ x

/-- A point maximizes the objective on `P` exactly when it belongs to `P` and its
objective value dominates those of all feasible points. -/
theorem isNodeOptimalPoint_iff
    (P : Set (Fin n → ℝ))
    (c x : Fin n → ℝ) :
    IsNodeOptimalPoint P c x ↔
      x ∈ P ∧ ∀ ⦃y : Fin n → ℝ⦄, y ∈ P → c ⬝ᵥ y ≤ c ⬝ᵥ x :=
  Iff.rfl

/-- A point attaining the maximum on `P` is feasible in `P`. -/
theorem IsNodeOptimalPoint.mem
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    (hx : IsNodeOptimalPoint P c x) :
    x ∈ P :=
  hx.1

/-- The objective value at any feasible point is at most the attained maximum. -/
theorem IsNodeOptimalPoint.objective_le
    {P : Set (Fin n → ℝ)}
    {c x y : Fin n → ℝ}
    (hx : IsNodeOptimalPoint P c x)
    (hy : y ∈ P) :
    c ⬝ᵥ y ≤ c ⬝ᵥ x :=
  hx.2 hy

/-- If `x` maximizes the linear objective on `P`, then the real
conditional supremum of the objective values on `P` equals the objective value at `x`. -/
lemma IsNodeOptimalPoint.value_eq
    {P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    (hx : IsNodeOptimalPoint P c x) :
    linear_objective_value P c = c ⬝ᵥ x := by
  -- The optimal witness gives a greatest attained objective value.
  have hgreatest : IsGreatest (linear_objective_values P c) (c ⬝ᵥ x) := by
    constructor
    · exact ⟨x, hx.mem, rfl⟩
    · intro y hy
      rcases hy with ⟨z, hzP, rfl⟩
      exact hx.objective_le hzP
  simpa [linear_objective_value] using hgreatest.csSup_eq

namespace LinearObjective

/-- The conditional supremum of the objective values on `P` lifted to `WithBot ℝ`.
The empty and unbounded-above images both have value `⊥`. -/
@[expose] noncomputable def valueWithBot
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ) : WithBot ℝ :=
  sSup (((↑) : ℝ → WithBot ℝ) '' linear_objective_values P c)

/-- `valueWithBot P c` unfolds to the `WithBot` supremum of the attained objective
values on `P`. -/
theorem valueWithBot_eq_sSup
    (P : Set (Fin n → ℝ))
    (c : Fin n → ℝ) :
    valueWithBot P c =
      sSup (((↑) : ℝ → WithBot ℝ) '' linear_objective_values P c) :=
  rfl

/-- An attained maximum on `P` bounds the lifted objective values on any subset `Q ⊆ P`. -/
lemma bddAbove_liftedValues_of_subset_of_optimalPoint
    {Q P : Set (Fin n → ℝ)}
    {c x : Fin n → ℝ}
    (hQP : Q ⊆ P)
    (hx : IsNodeOptimalPoint P c x) :
    BddAbove ((((↑) : ℝ → WithBot ℝ) '' linear_objective_values Q c)) := by
  -- Every branch-feasible point is still feasible for the parent LP, so the parent optimum
  -- bounds its objective value and hence the lifted objective image.
  refine ⟨↑(c ⬝ᵥ x), ?_⟩
  intro z hz
  rcases hz with ⟨r, hr, rfl⟩
  rcases hr with ⟨y, hyQ, rfl⟩
  have hyP : y ∈ P := hQP hyQ
  exact_mod_cast hx.objective_le hyP

/-- Enlarging the feasible region can only increase its lifted objective value if the larger
lifted objective image is bounded above. -/
lemma valueWithBot_mono
    {P₁ P₂ : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    (hP : P₁ ⊆ P₂)
    (hB : BddAbove ((((↑) : ℝ → WithBot ℝ) '' linear_objective_values P₂ c))) :
    valueWithBot P₁ c ≤ valueWithBot P₂ c := by
  rw [valueWithBot_eq_sSup, valueWithBot_eq_sSup]
  apply csSup_le_csSup' hB
  exact Set.image_mono (Set.image_mono hP)

end LinearObjective
