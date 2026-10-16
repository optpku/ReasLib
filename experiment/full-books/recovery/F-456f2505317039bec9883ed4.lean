import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_456f2505317039bec9883ed4



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} {m : ℕ}

/-
Definition 3.20 is `source-facing`. The ambient domain is finite-family inequality-constrained
optimization, and the owner abstractions for later KKT/Fritz-John developments are the chapter
feasible-set owner `inequality_feasible_set` together with the strict feasible set cut out by the
same constraint family. The primitive data are only the constraint family `g`; Slater's condition
is derived from the strict feasible-set owner as its nonemptiness. -/

/-  The strict feasible set of the inequality-constrained problem cut out by the family `g`. -/

def recovered_0 (g : Fin m → E → ℝ) : Set E :=
  {x | ∀ i, g i x < 0}


example : @recovered_0 = @_root_.strict_inequality_feasible_set := rfl
#print axioms recovered_0
variable {g : Fin m → E → ℝ}

/-  Membership in `strict_inequality_feasible_set g` means satisfying every inequality
constraint strictly. -/

@[simp] theorem recovered_1 {x : E} :
    x ∈ strict_inequality_feasible_set g ↔ ∀ i, g i x < 0 := by
  first
  | exact _root_.mem_strict_inequality_feasible_set
  | exact _root_.mem_strict_inequality_feasible_set (x := x)
  | solve | apply _root_.mem_strict_inequality_feasible_set <;> assumption

#print axioms recovered_1

theorem recovered_2 :
    strict_inequality_feasible_set g ⊆ inequality_feasible_set g := by
  first
  | exact _root_.strict_inequality_feasible_set_subset_inequality_feasible_set
  | solve | apply _root_.strict_inequality_feasible_set_subset_inequality_feasible_set <;> assumption

#print axioms recovered_2

def recovered_3 (g : Fin m → E → ℝ) : Prop :=
  (strict_inequality_feasible_set g).Nonempty

/-  Slater's condition holds exactly when some point satisfies every inequality constraint
strictly. -/

example : @recovered_3 = @_root_.slaters_condition := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (g : Fin m → E → ℝ) :
    slaters_condition g ↔ ∃ x : E, ∀ i : Fin m, g i x < 0 := by
  first
  | exact _root_.slaters_condition_iff
  | exact _root_.slaters_condition_iff (g := g)
  | solve | apply _root_.slaters_condition_iff <;> assumption

#print axioms recovered_4
end



end Recovery_F_456f2505317039bec9883ed4
