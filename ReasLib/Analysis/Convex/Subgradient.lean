/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic

/-!
# Subgradient and supergradient inequalities

`is_subgradient_at` expresses affine lower support by an algebraic dual
functional at a point in the effective domain of an extended-real function.
The support inequality can be checked on the effective domain and specializes
to the real supporting inequality for real-valued functions.

For real coordinate vectors, the module defines lower and upper affine supports
on a comparison set. A whole-space subgradient also gives a lower bound along
the ray in its own direction.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 8.
-/

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A functional `g : Module.Dual ℝ E` is a subgradient of
`f : E → EReal` at `x` when `x` lies in the effective domain of `f` and the
subgradient inequality `f y ≥ f x + g (y - x)` holds for every `y`. -/
def is_subgradient_at (f : E → EReal) (x : E) (g : Module.Dual ℝ E) : Prop :=
  x ∈ effective_domain f ∧ ∀ y : E, f y ≥ f x + (g (y - x) : EReal)

-- Proof sketch: one implication is immediate by restriction. For the converse, if `y` is outside
-- the effective domain then `¬ f y < ⊤`, hence `⊤ ≤ f y`; together with `f y ≤ ⊤` this gives
-- `f y = ⊤`, so the inequality is automatic there.
/-- The subgradient inequality may be checked only on the effective domain, since outside that set
`f y = ⊤` and the inequality is automatic. -/
theorem is_subgradient_at_iff_forall_mem_effective_domain
    (f : E → EReal) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at f x g ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, f y ≥ f x + (g (y - x) : EReal) := by
  constructor
  · rintro ⟨hx, hg⟩
    exact ⟨hx, fun y hy ↦ hg y⟩
  · rintro ⟨hx, hg⟩
    refine ⟨hx, fun y ↦ ?_⟩
    by_cases hy : y ∈ effective_domain f
    · exact hg y hy
    · have hy' : ¬ f y < ⊤ := by
        simpa [effective_domain] using hy
      have hfy_top : f y = ⊤ := le_antisymm le_top (not_lt.mp hy')
      simp [hfy_top]

/-- For a real-valued function, every point lies in the effective domain and the
subgradient predicate reduces to the usual affine lower-support inequality. -/
theorem is_subgradient_at_coe_iff (f : E → ℝ) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at (fun y ↦ (f y : EReal)) x g ↔ ∀ y : E, f y ≥ f x + g (y - x) := by
  constructor
  · intro hg y
    have h₀ : (f x : EReal) + (g (y - x) : EReal) ≤ (f y : EReal) := by
      simpa only [ge_iff_le] using hg.2 y
    have h : (((f x + g (y - x) : ℝ) : EReal) ≤ (f y : EReal)) := by
      simpa only [EReal.coe_add] using h₀
    exact EReal.coe_le_coe_iff.mp h
  · intro hg
    refine ⟨by simp [effective_domain], fun y ↦ ?_⟩
    have h₀ : f x + g (y - x) ≤ f y := by
      simpa only [ge_iff_le] using hg y
    have h : (((f x + g (y - x) : ℝ) : EReal) ≤ (f y : EReal)) :=
      EReal.coe_le_coe h₀
    simpa only [ge_iff_le, EReal.coe_add] using h

end

namespace ReasLib.Analysis.Convex

variable {n : ℕ}

/-- A function `g` has an affine lower-support inequality at `x` with slope
`s` on the comparison set `P` when the inequality holds at every point of `P`. -/
def is_subgradient_on
    {α : Type*} [LE α] [Add α] [CoeTC ℝ α]
    (g : (Fin n → ℝ) → α)
    (P : Set (Fin n → ℝ))
    (x s : Fin n → ℝ) : Prop :=
  ∀ y ∈ P, g y ≥ g x + ((∑ i, s i * (y i - x i) : ℝ) : α)

/-- A real function `φ` has supergradient `g` at `x` on `P` when the negated function has
subgradient `-g` there, with comparison points restricted to `P`. -/
abbrev is_supergradient_on
    (φ : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (x g : Fin n → ℝ) : Prop :=
  is_subgradient_on (fun x' ↦ -φ x') P x (-g)

/-- The supergradient condition on `P` is the affine upper-support inequality at every
comparison point in `P`. -/
theorem is_supergradient_on_iff
    (φ : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (x g : Fin n → ℝ) :
    is_supergradient_on φ P x g ↔
      ∀ x' ∈ P, φ x' ≤ φ x + ∑ j, g j * (x' j - x j) := by
  change (∀ y ∈ P, -φ x + (∑ j, (-g) j * (y j - x j)) ≤ -φ y) ↔ _
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← neg_add, neg_le_neg_iff]

/-- A whole-space subgradient of a real-valued function yields the affine lower bound at
every comparison point. -/
theorem is_subgradient_on_univ_ineq
    {g : (Fin n → ℝ) → ℝ} {x s : Fin n → ℝ}
    (hs : is_subgradient_on g Set.univ x s) (y : Fin n → ℝ) :
    g y ≥ g x + ∑ i, s i * (y i - x i) :=
  hs y (Set.mem_univ y)

/-- A slope is a whole-space subgradient of a real-valued function if its affine lower
bound holds at every comparison point. -/
theorem is_subgradient_on_univ_of_ineq
    {g : (Fin n → ℝ) → ℝ} {x s : Fin n → ℝ}
    (hs : ∀ y : Fin n → ℝ, g y ≥ g x + ∑ i, s i * (y i - x i)) :
    is_subgradient_on g Set.univ x s :=
  fun y _ ↦ hs y

open scoped Matrix

/-- A whole-space subgradient `s` at `x` bounds `g` from below along its own direction
by `g x + t * (s ⬝ᵥ s)` for every real step `t`. -/
theorem subgradient_self_ray_lower_bound
    (g : (Fin n → ℝ) → ℝ) (x s : Fin n → ℝ)
    (hs : is_subgradient_on g Set.univ x s) (t : ℝ) :
    g (x + t • s) ≥ g x + t * (s ⬝ᵥ s) := by
  have hlower := is_subgradient_on_univ_ineq hs (x + t • s)
  change g (x + t • s) ≥ g x + (s ⬝ᵥ ((x + t • s) - x)) at hlower
  rw [add_sub_cancel_left, dotProduct_smul] at hlower
  exact hlower

/-- Moving along a whole-space subgradient `s` by a nonnegative step cannot lower
the objective below its value at the base point. -/
theorem subgradient_self_ray_ge
    (g : (Fin n → ℝ) → ℝ) (x s : Fin n → ℝ)
    (hs : is_subgradient_on g Set.univ x s) {t : ℝ} (ht : 0 ≤ t) :
    g (x + t • s) ≥ g x := by
  -- Over the reals the self-dot-product is a sum of squares.
  have hdot : 0 ≤ s ⬝ᵥ s :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (s i)
  exact (le_add_of_nonneg_right (mul_nonneg ht hdot)).trans
    (subgradient_self_ray_lower_bound g x s hs t)

end ReasLib.Analysis.Convex
