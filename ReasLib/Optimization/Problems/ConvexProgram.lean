/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.FeasibleSet
public import ReasLib.Optimization.Duality.Lagrangian
public import Mathlib.Analysis.Convex.Function

/-!
# Convex programs for dual projected subgradient methods

`IsDualProjectedSubgradientProblem` packages a convex ambient set, a convex
objective, and finitely many convex inequalities `g i x ≤ 0`. It assumes a
strictly feasible point and a comparison minimizer over the ambient set for
every nonnegative-multiplier Lagrangian. The specified optimal set is nonempty
and the specified primal value is the greatest lower bound of the feasible
objective values.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- A convex inequality-constrained problem has a convex ambient set, globally convex
objective and constraints, a nonempty specified set of comparison minimizers, a greatest
lower bound for its feasible objective values, a strictly feasible point in the ambient set,
and a comparison minimizer over the ambient set for every nonnegative-multiplier Lagrangian.
The `IsMinOn` conditions assert comparison inequalities without requiring the comparison
minimizers to belong to the sets over which they minimize. -/
class IsDualProjectedSubgradientProblem {m : ℕ}
    (X XStar : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (fOpt : ℝ) : Prop where
  feasible_convex : Convex ℝ X
  objective_convex : ConvexOn ℝ Set.univ f
  constraint_convex (i : Fin m) : ConvexOn ℝ Set.univ (g i)
  optimal_set_eq :
    XStar = {x | IsMinOn f (dual_projected_subgradient_feasible_set X g) x}
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB (f '' dual_projected_subgradient_feasible_set X g) fOpt
  slater_condition_on_X :
    ∃ x ∈ X, ∀ i : Fin m, g i x < 0
  lagrangian_has_minimizer (lam : Fin m → NNReal) :
    ∃ x, IsMinOn (dual_projected_subgradient_lagrangian f g lam) X x

/-- The specified optimal set of a dual projected subgradient problem is nonempty, and its
specified optimal value is the greatest lower bound of the feasible objective values. -/
instance instFactDualProjectedSubgradientOptimalSetNonemptyAndOptimalValueIsGLB
    {m : ℕ} {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt : ℝ}
    [h : IsDualProjectedSubgradientProblem X XStar f g fOpt] :
    Fact
      (XStar.Nonempty ∧
        IsGLB (f '' dual_projected_subgradient_feasible_set X g) fOpt) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩

end
