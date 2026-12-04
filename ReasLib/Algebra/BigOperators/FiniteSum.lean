/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.Filter.Extr

/-!
# Finite sums of finite function families

A finite family of functions on a type is combined pointwise by summing its values over a finite
index type.
-/

open scoped BigOperators

universe u v w

section

variable {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α]

/-- The pointwise sum `x ↦ ∑ i, f i x` of a finite family `f` of functions from `E` into an
additive commutative monoid `α`. -/
public def finite_sum_objective (f : ι → E → α) : E → α :=
  fun x ↦ ∑ i, f i x

/-- Evaluating the pointwise sum `finite_sum_objective f` at `x` gives the finite sum
`∑ i, f i x`. -/
@[simp] public theorem finite_sum_objective_apply (f : ι → E → α) (x : E) :
    finite_sum_objective f x = ∑ i, f i x := by
  rfl

end

section

variable {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α] [Preorder α]

/-- Minimizing `finite_sum_objective f` on a set `C` is the same as minimizing the explicit
pointwise sum `y ↦ ∑ i, f i y` on `C`. -/
public theorem isMinOn_finite_sum_objective_iff {f : ι → E → α} {C : Set E} {x : E} :
    IsMinOn (finite_sum_objective f) C x ↔
      IsMinOn (fun y ↦ ∑ i, f i y) C x := by
  rfl

end

/-- Summing pointwise affine combinations in a real module gives the same affine
combination of the two sums, for any real coefficient `t`. -/
public theorem sum_components_convex_combo {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m : Nat} (x' y' : Fin m → E) (t : Real) :
    Finset.univ.sum (fun i => (1 - t) • x' i + t • y' i) =
      (1 - t) • Finset.univ.sum (fun i => x' i) +
        t • Finset.univ.sum (fun i => y' i) := by
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

/-- Every element of an additive commutative monoid is the sum of a family indexed by a
nonempty finite type. -/
public theorem Fintype.exists_univ_sum_eq {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (hι : Nonempty ι) (a : α) : ∃ f : ι → α, (∑ i, f i) = a := by
  classical
  obtain ⟨i⟩ := hι
  exact ⟨Pi.single i a, Fintype.sum_pi_single' i a⟩
