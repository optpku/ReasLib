import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cd14e12d7d4ac470f2be8037



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {α : Type v} [Preorder α]

/- Definition 8.2 is `source-facing`: it introduces the unconstrained minimization problem for an
objective `f` on the whole ambient space. The canonical mathlib owner for a global minimizer is
`IsMinOn f Set.univ x`, so this file exposes the corresponding solution-set view instead of adding
a bundled optimization-problem structure or a redundant alias for `f` itself. The Euclidean-space
setup from Definition 8.1 is not semantically active for this owner and is therefore omitted. -/

/-  Definition 8.2: the unconstrained problem `(P)` for an objective `f` is represented by the set
of points that globally minimize `f` on the whole ambient space. -/

def recovered_0 (f : E → α) : Set E :=
  {x | IsMinOn f Set.univ x}

-- Proof sketch: unfold `unconstrained_problem_solutions`; membership in the set is definitionally
-- the statement that the point is a global minimizer of `f`.
/-  A point belongs to the solution set of the unconstrained problem exactly when it globally
minimizes `f`. -/

example : @recovered_0 = @_root_.unconstrained_problem_solutions := rfl
#print axioms recovered_0

theorem recovered_1 {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ IsMinOn f Set.univ x := by
  first
  | exact _root_.mem_unconstrained_problem_solutions_iff
  | solve | apply _root_.mem_unconstrained_problem_solutions_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ ∀ y, f x ≤ f y := by
  first
  | exact _root_.mem_unconstrained_problem_solutions_iff_forall_le
  | solve | apply _root_.mem_unconstrained_problem_solutions_iff_forall_le <;> assumption

#print axioms recovered_2
end



end Recovery_F_cd14e12d7d4ac470f2be8037
