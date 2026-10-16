import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b702ab6845e1bf29aec872d7



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {m : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)

/- Definition 8.20 is `source-facing`: the textbook introduces the dual optimization problem for
the Chapter 8 inequality-constrained primal problem. Domain sampling against mathlib shows that
the canonical owner for the optimization viewpoint is `IsMaxOn`; the only genuinely new local
object is the nonnegative multiplier region `ℝ_+^m`, written here as the explicit coordinatewise
orthant in `EuclideanSpace ℝ (Fin m)`. As in Definition 8.17, the source-facing API is therefore
a feasible-set owner together with a companion `IsMaxOn` characterization, rather than a
surrogate package or an existential wrapper for optimal multipliers. -/

/-  Definition 8.20: the feasible multiplier region of the dual problem is the nonnegative
orthant `ℝ_+^m`. The dual problem maximizes the dual function `q` over this set. -/

def recovered_0 (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam | ∀ i : Fin m, 0 ≤ lam i}

-- Proof sketch: unfold `dual_problem_feasible_set`; membership is definitionally the
-- coordinatewise nonnegativity condition `∀ i, 0 ≤ λ i`.
/-  Helper for Definition 8.20: membership in `dual_problem_feasible_set m` means that every
coordinate of the multiplier vector is nonnegative. -/

example : @recovered_0 = @_root_.dual_problem_feasible_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {lam : Λ} :
    lam ∈ dual_problem_feasible_set m ↔ ∀ i : Fin m, 0 ≤ lam i := by
  first
  | exact _root_.mem_dual_problem_feasible_set
  | solve | apply _root_.mem_dual_problem_feasible_set <;> assumption

#print axioms recovered_1
section

variable {α : Type u} [Preorder α]

-- Proof sketch: rewrite `IsMaxOn q (dual_problem_feasible_set m) lam` using the canonical
-- characterization `isMaxOn_iff`, then keep the maximizer's feasibility explicit so the result
-- matches the textbook constrained maximization statement over `ℝ_+^m`.
/-  Helper for Definition 8.20: a feasible multiplier `lam` maximizes `q` on
`dual_problem_feasible_set m` exactly when it dominates every feasible comparison multiplier. -/

theorem recovered_2
    {q : Λ → α} {lam : Λ} :
    lam ∈ dual_problem_feasible_set m ∧
      IsMaxOn q (dual_problem_feasible_set m) lam ↔
      lam ∈ dual_problem_feasible_set m ∧
        ∀ μ, μ ∈ dual_problem_feasible_set m → q μ ≤ q lam := by
  first
  | exact _root_.isMaxOn_dual_problem_feasible_set_iff
  | solve | apply _root_.isMaxOn_dual_problem_feasible_set_iff <;> assumption

#print axioms recovered_2
end

end



end Recovery_F_b702ab6845e1bf29aec872d7
