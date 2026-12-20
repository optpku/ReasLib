/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Optimal values on feasible sets

The extended-real supremum of a real objective on a feasible set covers the empty
and unbounded cases. It bounds every feasible objective value from above, and its
value on a union is the maximum of the two individual suprema. The module also
defines the real infimum of the objective values for minimization in a
finite-dimensional normed space.
-/

public section

universe u

/-- The lifted optimal value of a real objective `f` on a feasible set `S`, recorded in `EReal`
so that empty feasible regions have value `⊥ = -∞` and unbounded-above regions have value
`⊤ = +∞`. -/
@[expose] noncomputable def optimalValue {α : Type u} (f : α → ℝ) (S : Set α) : EReal :=
  sSup ((fun x ↦ ((f x : ℝ) : EReal)) '' S)

/-- `optimalValue f S` unfolds to the supremum of the lifted objective values attained on `S`. -/
theorem optimalValue_eq_sSup
    {α : Type u} (f : α → ℝ) (S : Set α) :
    optimalValue f S = sSup ((fun x ↦ ((f x : ℝ) : EReal)) '' S) :=
  rfl

/-- Every point of `S` contributes a candidate value bounded above by `optimalValue f S`. -/
theorem le_optimalValue_of_mem
    {α : Type u} (f : α → ℝ) {S : Set α} {x : α}
    (hx : x ∈ S) :
    ((f x : ℝ) : EReal) ≤ optimalValue f S := by
  rw [optimalValue_eq_sSup]
  exact le_sSup ⟨x, hx, rfl⟩

/-- The lifted optimal value on `S₁ ∪ S₂` is the maximum of the lifted optimal values on `S₁`
and `S₂`. -/
theorem optimalValue_union_eq_max
    {α : Type u} (f : α → ℝ) (S₁ S₂ : Set α) :
    optimalValue f (S₁ ∪ S₂) = max (optimalValue f S₁) (optimalValue f S₂) := by
  rw [optimalValue_eq_sSup, optimalValue_eq_sSup, optimalValue_eq_sSup, Set.image_union, sSup_union]

/-- The real infimum of the objective values `f x` with `x ∈ Q1` in a finite-dimensional
real normed space. If a minimum is attained, this infimum is its value. -/
@[expose] noncomputable def primalInfimumValue {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] (Q1 : Set E1) (f : E1 → ℝ) : ℝ :=
  sInf (f '' Q1)
