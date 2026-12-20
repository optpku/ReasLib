/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# ε-optimality for extended-real objectives

A point is ε-optimal relative to a real reference value if it belongs
to the feasible set and its extended-real objective value is at most
the reference value plus ε. The characterization as a feasible sublevel
set makes both conditions available as membership lemmas.

## References

* Amir Beck, *First-Order Methods in Optimization*
  (2017), Chapter 8.
-/

universe u

@[expose] public section

section

variable {E : Type u}

/-- A point `x` is an `ε`-optimal solution for an extended-real objective `f` on `C`, relative
to a specified real reference value `fOpt`, when it lies in `C` and its objective value is at
most `fOpt + ε`. -/
def is_epsilon_optimal_solution
    (f : E → EReal) (C : Set E) (fOpt ε : ℝ) (x : E) : Prop :=
  x ∈ C ∩ f ⁻¹' Set.Iic (fOpt + ε : EReal)

-- Proof sketch: unfold `is_epsilon_optimal_solution`; the predicate was defined to be membership
-- in the feasible sublevel set `C ∩ f ⁻¹' Set.Iic (fOpt + ε)`.
/-- Unfolding `is_epsilon_optimal_solution` identifies it with membership in the feasible
`(fOpt + ε)`-sublevel set. -/
theorem is_epsilon_optimal_solution_def
    {f : E → EReal} {C : Set E} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_solution f C fOpt ε x ↔
      x ∈ C ∩ f ⁻¹' Set.Iic (fOpt + ε : EReal) := by
  -- The theorem is just the defining equation of the point predicate.
  simp [is_epsilon_optimal_solution]

/-- Membership in the feasible sublevel set at `fOpt + ε` is equivalent to feasibility
together with the objective-value bound. -/
lemma mem_feasible_sublevel_iff
    {f : E → EReal} {C : Set E} {fOpt ε : ℝ} {x : E} :
    x ∈ C ∩ f ⁻¹' Set.Iic (fOpt + ε : EReal) ↔
      x ∈ C ∧ f x ≤ (fOpt + ε : EReal) := by
  -- Normalize the intersection, preimage, and interval membership into a conjunction.
  simp [Set.mem_preimage]

-- Proof sketch: unfold `is_epsilon_optimal_solution`; membership in the intersection is exactly
-- feasibility together with membership in the real sublevel set `Set.Iic (fOpt + ε)`.
/-- A point is `ε`-optimal exactly when it is feasible and its objective value is at most
`fOpt + ε`. -/
@[simp] theorem is_epsilon_optimal_solution_iff
    {f : E → EReal} {C : Set E} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_solution f C fOpt ε x ↔ x ∈ C ∧ f x ≤ (fOpt + ε : EReal) := by
  -- Rewrite the predicate into feasible-sublevel membership and then flatten that membership.
  rw [is_epsilon_optimal_solution_def, mem_feasible_sublevel_iff]

end
