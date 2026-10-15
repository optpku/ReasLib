import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_5_feasible_set
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_de96edb8ebb54ed6f78072b5



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} {m : ℕ}

/- This file isolates the primitive feasible-set owner from Lemma 3.5. The owner abstraction is
the set cut out by a finite family of scalar inequalities; later residual-objective results are
derived API that should import this owner, not own it. -/

/-  The feasible set of the inequality-constrained problem cut out by the family `g`. -/

def recovered_0 (g : Fin m → E → ℝ) : Set E :=
  {x | ∀ i, g i x ≤ 0}


example : @recovered_0 = @_root_.inequality_feasible_set := rfl
#print axioms recovered_0
variable {g : Fin m → E → ℝ}

/-  Membership in `inequality_feasible_set g` means satisfying every inequality constraint
`g i x ≤ 0`. -/

@[simp] theorem recovered_1 {x : E} :
    x ∈ inequality_feasible_set g ↔ ∀ i, g i x ≤ 0 := by
  first
  | exact _root_.mem_inequality_feasible_set
  | solve | apply _root_.mem_inequality_feasible_set <;> assumption

#print axioms recovered_1
end



end Recovery_F_de96edb8ebb54ed6f78072b5
