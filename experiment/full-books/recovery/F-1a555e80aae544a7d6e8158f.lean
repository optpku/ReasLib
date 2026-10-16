import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_44
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1a555e80aae544a7d6e8158f




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m : ℕ}

/- Lemma 8.44 is `source-facing` in the Chapter 8 dual projected-subgradient API. The canonical
owner abstractions already present in the project are the feasible-set owner
`dual_projected_subgradient_feasible_set`, the Lagrangian owner
`dual_projected_subgradient_lagrangian`, and mathlib's `IsMinOn`. The source assumption package
`Assumption 8.41` is mathematically redundant for this optimality implication, so the public
statement keeps only the actual data used by the lemma: a nonnegative multiplier vector, a
Lagrangian minimizer over `X`, and the exact feasibility equation `g(xBar) = 0`. -/

-- Proof sketch: for any feasible `x`, the coordinatewise inequalities `g i x ≤ 0` and
-- nonnegativity of `lamBar i` give
-- `f xBar ≤ f xBar + lamBarᵀ g(xBar) ≤ f x + lamBarᵀ g(x) ≤ f x`. The hypothesis
-- `g i xBar = 0` makes `xBar` feasible and identifies the Lagrangian value at `xBar` with
-- `f xBar`.
/-  Helper for Lemma 8.44: if `xBar ∈ X` and every constraint value at `xBar` is zero, then
`xBar` belongs to the primal feasible set. -/

lemma recovered_0
    {X : Set E} {g : Fin m → E → ℝ} {xBar : E}
    (hxBar : xBar ∈ X) (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g := by
  first
  | exact _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set
  | exact _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set (X := X) (g := g) (xBar := xBar) (hxBar := hxBar) (hzero := hzero)
  | solve | apply _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set <;> assumption

#print axioms recovered_0

lemma recovered_1
    {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E}
    (hzero : ∀ i : Fin m, g i xBar = 0) :
    dual_projected_subgradient_lagrangian f g lamBar xBar = f xBar := by
  first
  | exact _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero
  | exact _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero (f := f) (g := g) (lamBar := lamBar) (xBar := xBar) (hzero := hzero)
  | solve | apply _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero <;> assumption

#print axioms recovered_1

lemma recovered_2
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {x : E}
    (hx : x ∈ dual_projected_subgradient_feasible_set X g) :
    dual_projected_subgradient_lagrangian f g lamBar x ≤ f x := by
  first
  | exact _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible
  | exact _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible (X := X) (f := f) (g := g) (lamBar := lamBar) (x := x) (hx := hx)
  | solve | apply _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible <;> assumption

#print axioms recovered_2

theorem recovered_3
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E}
    (hxBar : xBar ∈ X)
    (hmin : IsMinOn (dual_projected_subgradient_lagrangian f g lamBar) X xBar)
    (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g ∧
      IsMinOn f (dual_projected_subgradient_feasible_set X g) xBar := by
  first
  | exact _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero
  | exact _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero (X := X) (f := f) (g := g) (lamBar := lamBar) (xBar := xBar) (hxBar := hxBar) (hmin := hmin) (hzero := hzero)
  | solve | apply _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero <;> assumption

#print axioms recovered_3
end



end Recovery_F_1a555e80aae544a7d6e8158f
