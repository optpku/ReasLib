/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

/-!
# Feasible multipliers for inequality constraints

The feasible dual multipliers form the nonnegative orthant in a finite
Euclidean space. The coordinate equivalence identifies this set with the
product of the intervals `[0, ∞)`. A dual objective is maximized at a point
of the orthant exactly when its value dominates every feasible comparison.
-/

@[expose] public section

universe u

section

variable {m : ℕ}

/-- The feasible multiplier region of the dual problem is the coordinatewise nonnegative
orthant in `EuclideanSpace ℝ (Fin m)`. -/
def dual_problem_feasible_set (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam | ∀ i : Fin m, 0 ≤ lam i}

-- Proof sketch: unfold `dual_problem_feasible_set`; membership is definitionally the
-- coordinatewise nonnegativity condition `∀ i, 0 ≤ λ i`.
/-- Membership in `dual_problem_feasible_set m` means that every
coordinate of the multiplier vector is nonnegative. -/
@[simp] theorem mem_dual_problem_feasible_set {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ dual_problem_feasible_set m ↔ ∀ i : Fin m, 0 ≤ lam i := by
  -- Unfolding the set-builder exposes exactly the coordinatewise nonnegativity condition.
  rfl

/-- A Euclidean vector lies in the dual feasible set exactly when its coordinates under
`EuclideanSpace.equiv` lie in the product of the closed lower intervals `Set.Ici 0`. -/
@[simp] theorem equiv_mem_pi_Ici_iff_mem_dual_problem_feasible_set
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n)} :
    EuclideanSpace.equiv (Fin n) ℝ f ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ici (0 : ℝ)) ↔
      f ∈ dual_problem_feasible_set n := by
  calc
    _ ↔ ∀ i : Fin n, 0 ≤ f i := by
      simp only [Set.mem_pi, Set.mem_Ici, Set.mem_univ, forall_true_left]
      rfl
    _ ↔ _ := mem_dual_problem_feasible_set.symm

/-- The nonnegative orthant of feasible dual multipliers is the preimage under
`EuclideanSpace.equiv` of the coordinatewise product of the intervals `Set.Ici 0`. -/
theorem dual_problem_feasible_set_eq_preimage_pi_Ici (n : ℕ) :
    dual_problem_feasible_set n =
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Set.pi Set.univ (fun _ : Fin n ↦ Set.Ici (0 : ℝ)) := by
  ext f
  exact equiv_mem_pi_Ici_iff_mem_dual_problem_feasible_set.symm

section

variable {α : Type u} [Preorder α]

-- Proof sketch: rewrite `IsMaxOn q (dual_problem_feasible_set m) lam` using the canonical
-- characterization `isMaxOn_iff`, then keep the maximizer's feasibility explicit so the result
-- expresses constrained maximization over the nonnegative orthant.
/-- A feasible multiplier `lam` maximizes `q` on
`dual_problem_feasible_set m` exactly when it dominates every feasible comparison multiplier. -/
theorem isMaxOn_dual_problem_feasible_set_iff
    {q : EuclideanSpace ℝ (Fin m) → α} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ dual_problem_feasible_set m ∧
      IsMaxOn q (dual_problem_feasible_set m) lam ↔
      lam ∈ dual_problem_feasible_set m ∧
        ∀ μ, μ ∈ dual_problem_feasible_set m → q μ ≤ q lam := by
  -- `IsMaxOn` only gives comparison inequalities on feasible points,
  -- so the maximizer's own feasibility must be recorded explicitly on the left-hand side.
  constructor
  · rintro ⟨hlam, hmax⟩
    rw [isMaxOn_iff] at hmax
    refine ⟨hlam, ?_⟩
    -- Every feasible comparison multiplier lies in the same feasible set, so `IsMaxOn` applies.
    intro μ hμ
    exact hmax μ hμ
  · rintro ⟨hlam, hmax⟩
    refine ⟨hlam, ?_⟩
    rw [isMaxOn_iff]
    -- Rewriting the comparison premise to feasible-set membership reduces the goal to `hmax`.
    intro μ hμ
    exact hmax μ hμ

end

end

end
