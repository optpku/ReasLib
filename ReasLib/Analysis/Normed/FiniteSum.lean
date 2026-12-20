/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring.Basic
import ReasLib.Analysis.Real.FiniteSum

/-!
# Norm and energy bounds for finite sums

If each summand outside a distinguished index has norm at most `δ`, then
their sum has norm at most `δ` times the number of remaining indices. The module
also bounds the sum with a separate principal term by assigning half the allowed
error to that term and half to the other summands. The same estimate holds
uniformly when the bounds hold pointwise on a set.

Weighted Cauchy–Schwarz gives the second set of bounds. They also apply
to seminormed groups, with no scalar multiplication on the target.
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

namespace Finset

variable {ι κ X : Type*} [SeminormedAddCommGroup X]

/-- Minkowski's inequality for finite families with possibly different
seminormed target groups at each index. -/
theorem sum_norm_add_sq_le {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (s : Finset ι) (x y : ∀ i, E i) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ A ^ 2) (hy : ∑ i ∈ s, ‖y i‖ ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, ‖x i + y i‖ ^ 2 ≤ (A + B) ^ 2 := by
  refine (sum_le_sum (s := s) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 2).trans ?_
  exact (Real.sum_add_sq_le_rhs_sq s (fun i => ‖x i‖) (fun i => ‖y i‖)).trans
    (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_le_add (Real.sqrt_le_iff.mpr ⟨hA, hx⟩) (Real.sqrt_le_iff.mpr ⟨hB, hy⟩)) 2)

/-- Minkowski's inequality for a finite sum of families. Both the outer
index set and the summation set can be empty. Each outer index may carry
its own seminormed group. -/
theorem sum_norm_sum_sq_le {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (s : Finset ι) (t : Finset κ) (x : κ → ∀ i, E i) (b : κ → ℝ)
    (hb : ∀ j ∈ t, 0 ≤ b j)
    (hx : ∀ j ∈ t, ∑ i ∈ s, ‖x j i‖ ^ 2 ≤ b j ^ 2) :
    ∑ i ∈ s, ‖∑ j ∈ t, x j i‖ ^ 2 ≤ (∑ j ∈ t, b j) ^ 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have hbt : ∀ k ∈ t, 0 ≤ b k := fun k hk => hb k (mem_insert_of_mem hk)
    simp only [sum_insert hj]
    exact s.sum_norm_add_sq_le (x j) (fun i => ∑ k ∈ t, x k i)
      (hb j (mem_insert_self _ _)) (sum_nonneg hbt)
      (hx j (mem_insert_self _ _)) (ih hbt fun k hk => hx k (mem_insert_of_mem hk))

/-- Weighted Cauchy–Schwarz for the norm of a sum. The weights need
only be positive on the summation set. -/
theorem norm_sum_sq_le_sum_mul_sum_div (s : Finset ι) (x : ι → X)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, ‖x i‖ ^ 2 / w i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s x) 2).trans ?_
  rw [mul_comm]
  exact (div_le_iff₀ (sum_pos hw hs)).mp
    (sq_sum_div_le_sum_sq_div s (fun i => ‖x i‖) (g := w) hw)

/-- The uniform-weight estimate, including the empty sum. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq (s : Finset ι) (x : ι → X) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  simpa using s.norm_sum_sq_le_sum_mul_sum_div x (fun _ => 1) fun _ _ => one_pos

/-- Sum the uniform-weight estimate over a family of seminorms. -/
theorem sum_norm_sum_sq_le_card_mul_sum {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (s : Finset ι) (t : Finset κ) (x : κ → ∀ i, E i) :
    ∑ i ∈ s, ‖∑ j ∈ t, x j i‖ ^ 2 ≤
      (t.card : ℝ) * ∑ j ∈ t, ∑ i ∈ s, ‖x j i‖ ^ 2 := by
  rw [sum_comm (s := t), mul_sum]
  exact sum_le_sum fun i _ => t.norm_sum_sq_le_card_mul_sum_norm_sq (fun j => x j i)

/-- The sum of the norms is bounded by the square root of the size
of the summation set times its total squared norm. -/
theorem sum_norm_le_sqrt_card_mul_sum_norm_sq (s : Finset ι) (x : ι → X) :
    ∑ i ∈ s, ‖x i‖ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [Real.norm_eq_abs, sq_abs] using
    s.norm_sum_sq_le_card_mul_sum_norm_sq (fun i => ‖x i‖)

/-- Bound two sums together, without a separate triangle estimate. -/
theorem norm_neg_sum_add_sum_sq_le_card
    (s : Finset ι) (t : Finset κ) (x : ι → X) (y : κ → X) :
    ‖- (∑ i ∈ s, x i) + (∑ j ∈ t, y j)‖ ^ 2 ≤
      ((s.card : ℝ) + t.card) *
        ((∑ i ∈ s, ‖x i‖ ^ 2) + ∑ j ∈ t, ‖y j‖ ^ 2) := by
  simpa [sum_disjSum] using (s.disjSum t).norm_sum_sq_le_card_mul_sum_norm_sq
    (Sum.elim (fun i => -x i) y)

/-- A common bound on the individual terms gives a bound on a signed sum.
Both summation sets may be empty. -/
theorem norm_neg_sum_add_sum_sq_le_of_norm_le
    (s : Finset ι) (t : Finset κ) (x : ι → X) (y : κ → X) {B : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ B) (hy : ∀ j ∈ t, ‖y j‖ ≤ B) :
    ‖- (∑ i ∈ s, x i) + (∑ j ∈ t, y j)‖ ^ 2 ≤
      ((s.card : ℝ) + t.card) ^ 2 * B ^ 2 := by
  refine (norm_neg_sum_add_sum_sq_le_card s t x y).trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [add_mul]
  exact add_le_add
    ((sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2)).trans_eq
      (by rw [sum_const, nsmul_eq_mul]))
    ((sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hy j hj) 2)).trans_eq
      (by rw [sum_const, nsmul_eq_mul]))

end Finset
