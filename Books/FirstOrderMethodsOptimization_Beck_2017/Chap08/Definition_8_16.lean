module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.Extr

public import ReasLib.Algebra.BigOperators.FiniteSum

@[expose] public section

open scoped BigOperators

universe u v w

/- Definition 8.16: the aggregate objective `x ↦ ∑ i, f i x` obtained by summing the component
functions `f i`. -/
#check (finite_sum_objective :
  ∀ {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α],
    (ι → E → α) → E → α)

/- Definition 8.16: evaluating the aggregate objective at `x` gives the sum of the component
values `f i x`. -/
#check (finite_sum_objective_apply :
  ∀ {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α]
    (f : ι → E → α) (x : E),
    finite_sum_objective f x = ∑ i, f i x)

/- Definition 8.16: minimizing the aggregate objective on `C` is exactly minimizing the explicit
pointwise sum `y ↦ ∑ i, f i y` on `C`. -/
#check (isMinOn_finite_sum_objective_iff :
  ∀ {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α] [Preorder α]
    {f : ι → E → α} {C : Set E} {x : E},
    IsMinOn (finite_sum_objective f) C x ↔
      IsMinOn (fun y ↦ ∑ i, f i y) C x)
