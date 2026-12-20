/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Notation.Pi.Defs
public import ReasLib.Order.Minimizer

/-!
# The generalized conditional-gradient subproblem

At a base point `x`, the subproblem objective adds the linear form
`p ↦ ⟪p, ∇ f(x)⟫` to the extended-real penalty `g`. The argmin is the set
of all global minimizers, with a membership lemma expressing the minimizing
property directly.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The generalized conditional-gradient linearized subproblem at `x`, namely the objective
`p ↦ ⟪p, ∇ f(x)⟫ + g(p)`, given by the pointwise sum of the linearization term and `g`. -/
abbrev generalized_conditional_gradient_subproblem
    (f : E → ℝ) (g : E → EReal) (x : E) : E → EReal :=
  (fun p ↦ ((inner ℝ p (∇ f x) : ℝ) : EReal)) + g

/-- Evaluating the generalized conditional-gradient subproblem at `p` gives
`⟪p, ∇ f(x)⟫ + g(p)`. -/
@[simp] theorem generalized_conditional_gradient_subproblem_apply
    (f : E → ℝ) (g : E → EReal) (x p : E) :
    generalized_conditional_gradient_subproblem f g x p =
      ((inner ℝ p (∇ f x) : ℝ) : EReal) + g p :=
  rfl

/-- The set of global minimizers of the generalized conditional-gradient linearized subproblem
at `x`, without choosing a canonical minimizer. -/
abbrev generalized_conditional_gradient_argmin
    (f : E → ℝ) (g : E → EReal) (x : E) : Set E :=
  unconstrained_problem_solutions (generalized_conditional_gradient_subproblem f g x)

/-- The generalized conditional-gradient argmin set is the unconstrained solution set of the
linearized subproblem at `x`. -/
theorem generalized_conditional_gradient_argmin_def
    (f : E → ℝ) (g : E → EReal) (x : E) :
    generalized_conditional_gradient_argmin f g x =
      unconstrained_problem_solutions (generalized_conditional_gradient_subproblem f g x) :=
  rfl

/-- A point `p` belongs to `generalized_conditional_gradient_argmin f g x` exactly when it
globally minimizes the objective `q ↦ ⟪q, ∇ f(x)⟫ + g(q)`. -/
@[simp] theorem mem_generalized_conditional_gradient_argmin_iff
    {f : E → ℝ} {g : E → EReal} {x p : E} :
    p ∈ generalized_conditional_gradient_argmin f g x ↔
      IsMinOn (generalized_conditional_gradient_subproblem f g x) Set.univ p :=
  mem_unconstrained_problem_solutions_iff

end
