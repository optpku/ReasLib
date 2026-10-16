import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_37b1bdedb608e46d9b1d23ae



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {α : Type v} [Preorder α]

/- This item is `source-facing`: the displayed model is a constrained minimization problem with
objective `f` and feasible set `C`. In this domain the canonical minimizer owner is mathlib's
`IsMinOn`, and Chapter 8 already represents optimization models by their solution sets rather than
by bundled problem structures. The public API below therefore exposes the set of feasible
minimizers of `f` on `C`. -/

/-  Definition 8.5: the constrained minimization model `min {f(x) : x ∈ C}` is represented by the
set of feasible points that minimize `f` over `C`. -/

def recovered_0 (f : E → α) (C : Set E) : Set E :=
  {x | x ∈ C ∧ IsMinOn f C x}

-- Proof sketch: unfold `constrained_problem_solutions`; membership is definitionally feasibility
-- together with the owner predicate `IsMinOn` on the same feasible set.
/-  A point belongs to `constrained_problem_solutions f C` exactly when it is feasible for `C` and
minimizes `f` on `C`. -/

example : @recovered_0 = @_root_.constrained_problem_solutions := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ IsMinOn f C x := by
  first
  | exact _root_.mem_constrained_problem_solutions_iff
  | solve | apply _root_.mem_constrained_problem_solutions_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ ∀ y ∈ C, f x ≤ f y := by
  first
  | exact _root_.mem_constrained_problem_solutions_iff_mem_and_forall_le
  | solve | apply _root_.mem_constrained_problem_solutions_iff_mem_and_forall_le <;> assumption

#print axioms recovered_2
end



end Recovery_F_37b1bdedb608e46d9b1d23ae
