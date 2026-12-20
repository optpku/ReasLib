/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import ReasLib.Order.Minimizer

/-!
# Proximal objectives and mappings

For an extended-real-valued function `f` on a normed additive group,
`proximal_objective f x` adds half the squared distance to `x` to the
function value. The set-valued mapping `prox[f] x` consists of all global
minimizers of this objective. Its membership lemma expresses that a candidate
achieves a value no greater than the value at any other point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- The proximal objective at `x` is the function `u ↦ f u + (1 / 2) * ‖u - x‖^2`. -/
public def proximal_objective (f : E → EReal) (x : E) : E → EReal :=
  fun u ↦ f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal)

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- Evaluating the proximal objective at `u` expands to `f u + (1 / 2) ‖u - x‖²`. -/
@[simp] public theorem proximal_objective_apply (f : E → EReal) (x u : E) :
    proximal_objective f x u = f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
  rfl

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- The proximal mapping of `f` at `x` is the set of global minimizers of the proximal objective
`u ↦ f u + (1 / 2) * ‖u - x‖^2`. -/
public def prox (f : E → EReal) (x : E) : Set E :=
  unconstrained_problem_solutions (proximal_objective f x)

notation "prox[" f "]" => prox f

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- A point `u` belongs to `prox[f] x` exactly when it globally minimizes the proximal objective at
`x`. -/
@[simp] public theorem mem_proximal_mapping_iff {f : E → EReal} {x u : E} :
    u ∈ prox[f] x ↔ IsMinOn (proximal_objective f x) Set.univ u :=
  mem_unconstrained_problem_solutions_iff

-- Proof sketch: unfold `prox[extendedIndicator C] x` and `extendedIndicator`. On `C`, the
-- proximal objective reduces to `(1 / 2) ‖y - x‖^2`, while outside `C` it is `⊤`, so its
-- minimizers are exactly the minimizers of `y ↦ ‖y - x‖^2` on `C`. Because `t ↦ t^2` is strictly
-- increasing on `[0, ∞)`, these are the same as the minimizers of `y ↦ ‖y - x‖` on `C`, namely
-- the points of `P[C] x`.

end
