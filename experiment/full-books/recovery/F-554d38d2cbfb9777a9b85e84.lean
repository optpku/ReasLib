import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_554d38d2cbfb9777a9b85e84



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/- Definition 8.12 is `source-facing`: the textbook introduces the pointwise notion of an
`ε`-optimal feasible point for a constrained minimization problem. In this chapter the canonical
owner data for that notion is the feasible real sublevel set `C ∩ f ⁻¹' Set.Iic (fOpt + ε)`, so
the public API records the point predicate directly as membership in that set, with no extra
problem wrapper. -/

/-  Definition 8.12: a vector `x` is an `ε`-optimal solution of `min {f(x) : x ∈ C}` when `x`
lies in `C` and its objective value is at most `fOpt + ε`. -/

def recovered_0
    (f : E → EReal) (C : Set E) (fOpt ε : ℝ) (x : E) : Prop :=
  x ∈ C ∩ f ⁻¹' Set.Iic (fOpt + ε : EReal)

-- Proof sketch: unfold `is_epsilon_optimal_solution`; the predicate was defined to be membership
-- in the feasible sublevel set `C ∩ f ⁻¹' Set.Iic (fOpt + ε)`.
/-  Unfolding `is_epsilon_optimal_solution` identifies it with membership in the feasible
`(fOpt + ε)`-sublevel set. -/

example : @recovered_0 = @_root_.is_epsilon_optimal_solution := rfl
#print axioms recovered_0

theorem recovered_1
    {f : E → EReal} {C : Set E} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_solution f C fOpt ε x ↔
      x ∈ C ∩ f ⁻¹' Set.Iic (fOpt + ε : EReal) := by
  first
  | exact _root_.is_epsilon_optimal_solution_def
  | solve | apply _root_.is_epsilon_optimal_solution_def <;> assumption

#print axioms recovered_1

lemma recovered_2
    {f : E → EReal} {C : Set E} {fOpt ε : ℝ} {x : E} :
    x ∈ C ∩ f ⁻¹' Set.Iic (fOpt + ε : EReal) ↔
      x ∈ C ∧ f x ≤ (fOpt + ε : EReal) := by
  first
  | exact _root_.mem_feasible_sublevel_iff
  | solve | apply _root_.mem_feasible_sublevel_iff <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    {f : E → EReal} {C : Set E} {fOpt ε : ℝ} {x : E} :
    is_epsilon_optimal_solution f C fOpt ε x ↔ x ∈ C ∧ f x ≤ (fOpt + ε : EReal) := by
  first
  | exact _root_.is_epsilon_optimal_solution_iff
  | solve | apply _root_.is_epsilon_optimal_solution_iff <;> assumption

#print axioms recovered_3
end



end Recovery_F_554d38d2cbfb9777a9b85e84
