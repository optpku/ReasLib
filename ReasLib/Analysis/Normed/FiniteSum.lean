/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.Basic

/-!
# Norm bounds for finite sums with one omitted term

If each summand outside a distinguished index has norm at most `δ`, then
their sum has norm at most `δ` times the number of remaining indices. The module
also bounds the sum with a separate principal term by assigning half the allowed
error to that term and half to the other summands. The same estimate holds
uniformly when the bounds hold pointwise on a set.
-/

public section

open scoped BigOperators

namespace LocalCutoff.GraphTransform

/-- Replacing the summand at `i₀` by zero gives a sum of norm at most `ε` if
each other summand has norm at most `δ` and the real cardinality budget
`(Fintype.card ι - 1) * δ` is at most `ε`. -/
theorem norm_sum_if_eq_zero_le
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (f : ι → E) (i₀ : ι) (δ ε : ℝ)
    (hterm : ∀ i, i ≠ i₀ → ‖f i‖ ≤ δ)
    (hbudget : ((Fintype.card ι : ℝ) - 1) * δ ≤ ε) :
    ‖∑ i, if i = i₀ then 0 else f i‖ ≤ ε := by
  calc
    ‖∑ i, if i = i₀ then 0 else f i‖ ≤
        ∑ i, ‖if i = i₀ then 0 else f i‖ := by
      exact norm_sum_le Finset.univ (fun i => if i = i₀ then 0 else f i)
    _ ≤ ∑ i, (if i = i₀ then 0 else δ) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : i = i₀
      · simp [h]
      · simpa only [ite_eq_right h] using hterm i h
    _ = ((Fintype.card ι : ℝ) - 1) * δ := by
      calc
        (∑ i, (if i = i₀ then 0 else δ)) =
            ∑ i, (δ - if i = i₀ then δ else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : i = i₀ <;> simp [h]
        _ = (∑ i, δ) - ∑ i, (if i = i₀ then δ else 0) := by
          rw [Finset.sum_sub_distrib]
        _ = ((Fintype.card ι : ℝ) - 1) * δ := by
          rw [Finset.sum_const, Fintype.sum_ite_eq', Finset.card_univ, nsmul_eq_mul]
          ring
    _ ≤ ε := hbudget

universe u v

/-- If the principal term has norm at most `ε / 2`, and the cardinality
budget for the branches other than the distinguished one is at most `ε / 2`,
then adding the principal term to the sum with the distinguished branch
replaced by zero gives a term of norm at most `ε`. -/
theorem residual_norm_le_of_principal_and_nonDistinguished
    {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E]
    (distinguished : ι) (principal : E) (branches : ι → E)
    (δ ε : ℝ)
    (hprincipal : ‖principal‖ ≤ ε / 2)
    (hbranch : ∀ i, i ≠ distinguished → ‖branches i‖ ≤ δ)
    (hbudget : ((Fintype.card ι : ℝ) - 1) * δ ≤ ε / 2) :
    ‖principal + ∑ i, if i = distinguished then 0 else branches i‖ ≤ ε := by
  have hsum :
      ‖∑ i, if i = distinguished then 0 else branches i‖ ≤ ε / 2 :=
    norm_sum_if_eq_zero_le branches distinguished δ (ε / 2) hbranch hbudget
  calc
    ‖principal + ∑ i, if i = distinguished then 0 else branches i‖ ≤
        ‖principal‖ + ‖∑ i, if i = distinguished then 0 else branches i‖ :=
      norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hprincipal hsum
    _ = ε := by ring

/-- On an arbitrary set `K`, a principal norm bound of `ε / 2` and a uniform
cardinality budget of `ε / 2` for the branches other than the distinguished one
bound the principal term plus the sum with that branch replaced by zero by
`ε` at every point of `K` and every real argument. -/
theorem norm_add_sum_if_eq_zero_le_on
    {ι : Type u} {Θ : Type v} {E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (distinguished : ι) (K : Set Θ) (principal : Θ → E)
    (branches : ι → Θ → ℝ → E) (δ ε : ℝ)
    (hprincipal : ∀ u ∈ K, ‖principal u‖ ≤ ε / 2)
    (hbranch : ∀ i, i ≠ distinguished → ∀ u ∈ K, ∀ t : ℝ,
      ‖branches i u t‖ ≤ δ)
    (hbudget : ((Fintype.card ι : ℝ) - 1) * δ ≤ ε / 2) :
    ∀ u ∈ K, ∀ t : ℝ,
      ‖principal u + ∑ i, if i = distinguished then 0 else branches i u t‖ ≤ ε := by
  intro u hu t
  exact residual_norm_le_of_principal_and_nonDistinguished distinguished
    (principal u) (fun i ↦ branches i u t) δ ε (hprincipal u hu)
    (fun i hi ↦ hbranch i hi u hu t) hbudget

end LocalCutoff.GraphTransform
