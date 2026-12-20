/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

/-!
# Exact line search along the negative gradient

At a point `x`, the exact line-search step sizes form the set of nonnegative
minimizers of `t ↦ f (x - t • ∇ f x)` over the nonnegative real ray. The
membership lemma expresses feasibility and optimality on the ray, and the
set is contained in the nonnegative reals.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact line search stepsizes at `x` are the nonnegative scalars that minimize
`t ↦ f (x - t • ∇ f x)` over all nonnegative step sizes. -/
def exact_line_search_stepsizes (f : E → ℝ) (x : E) : Set ℝ :=
  {t | t ∈ Set.Ici (0 : ℝ) ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t}

-- Proof sketch: unfold `exact_line_search_stepsizes`; membership is definitionally the conjunction
-- that `t` is feasible (`t ≥ 0`) and that it minimizes the line-search objective on the feasible
-- ray `Set.Ici 0`.
/-- A scalar belongs to `exact_line_search_stepsizes f x` exactly when it is nonnegative and
minimizes `t ↦ f (x - t • ∇ f x)` over all nonnegative step sizes. -/
@[simp] theorem mem_exact_line_search_stepsizes_iff {f : E → ℝ} {x : E} {t : ℝ} :
    t ∈ exact_line_search_stepsizes f x ↔
      0 ≤ t ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t := by
  -- Expand the set-valued definition and simplify feasibility on `Set.Ici 0`.
  simp [exact_line_search_stepsizes]

-- Proof sketch: every member of `exact_line_search_stepsizes f x` satisfies the defining
-- conjunction from `mem_exact_line_search_stepsizes_iff`, and its first component is exactly the
-- feasibility condition `0 ≤ t`.
/-- Every exact line search stepsize is nonnegative. -/
theorem exact_line_search_stepsizes_subset_Ici (f : E → ℝ) (x : E) :
    exact_line_search_stepsizes f x ⊆ Set.Ici (0 : ℝ) := by
  intro t ht
  -- Project the feasibility component from the membership characterization.
  rw [Set.mem_Ici]
  exact (mem_exact_line_search_stepsizes_iff.mp ht).1

end
