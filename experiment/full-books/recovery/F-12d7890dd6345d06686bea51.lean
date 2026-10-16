import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_12d7890dd6345d06686bea51



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {α : Type v} [Add α]

/- Definition 10.2 is `source-facing`: the textbook introduces the composite optimization model
through its objective `F(x) = f(x) + g(x)`. The `core/canonical` owner of that mathematics is the
ordinary pointwise addition on the function space `E → α`, so this file should expose only a thin
source-facing name together with atomic bridges back to the canonical additive API. -/

/-  Definition 10.2: the composite model objective is the pointwise sum `F(x) = f(x) + g(x)`
whose minimization over `E` is the composite optimization problem. -/

abbrev recovered_0 (f g : E → α) : E → α := f + g

-- Proof sketch: `composite_model_objective` is definitionally the canonical pointwise sum `f + g`.
/-  The source-facing Chapter 10 objective is exactly the canonical pointwise sum `f + g`. -/

example : @recovered_0 = @_root_.composite_model_objective := rfl
#print axioms recovered_0

theorem recovered_1 (f g : E → α) :
    composite_model_objective f g = f + g := by
  first
  | exact _root_.composite_model_objective_eq_add
  | solve | apply _root_.composite_model_objective_eq_add <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (f g : E → α) (x : E) :
    composite_model_objective f g x = f x + g x := by
  first
  | exact _root_.composite_model_objective_apply
  | solve | apply _root_.composite_model_objective_apply <;> assumption

#print axioms recovered_2
end

section

variable {E : Type u} {α : Type v} [Add α] [Preorder α]

-- Proof sketch: `composite_model_objective f g` is definitionally the canonical pointwise sum
-- `f + g`.
/-  On any domain `s`, minimizing the composite model objective is exactly minimizing the
canonical pointwise sum `f + g` on `s`; the textbook `Set.univ` case is the specialization
`s = Set.univ`. -/

theorem recovered_3
    {f g : E → α} {s : Set E} {x : E} :
    IsMinOn (composite_model_objective f g) s x ↔
      IsMinOn (f + g) s x := by
  first
  | exact _root_.isMinOn_composite_model_objective_iff
  | solve | apply _root_.isMinOn_composite_model_objective_iff <;> assumption

#print axioms recovered_3
end



end Recovery_F_12d7890dd6345d06686bea51
