import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6009ab47f871662674b6cec






-- Declarations for this support owner are maintained manually.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

recall effective_domain
recall conjugate_function

/- This support owner file exposes the continuous-dual view of Chapter 4's Fenchel conjugate.
The bridge is a thin pullback of `conjugate_function` along the canonical coercion
`StrongDual ℝ E → Module.Dual ℝ E`, so downstream files can work on the normed dual without
introducing a second root owner for conjugation. -/

/-  The Fenchel conjugate on the continuous dual, obtained by restricting the Chapter 4 owner
`conjugate_function` along the canonical coercion `StrongDual ℝ E → Module.Dual ℝ E`. -/

noncomputable abbrev recovered_0 (f : E → EReal) : StrongDual ℝ E → EReal :=
  fun y ↦ conjugate_function f y

/-  Evaluating the continuous-dual Fenchel conjugate is the same as evaluating the Chapter 4 owner
at the underlying algebraic functional. -/

example : @recovered_0 = @_root_.conjugate_function_strongDual := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (f : E → EReal) (y : StrongDual ℝ E) :
    conjugate_function_strongDual f y = conjugate_function f y := by
  first
  | exact _root_.conjugate_function_strongDual_apply
  | exact _root_.conjugate_function_strongDual_apply (f := f) (y := y)
  | solve | apply _root_.conjugate_function_strongDual_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    {f : E → EReal} {y : StrongDual ℝ E} :
    y ∈ effective_domain (conjugate_function_strongDual f) ↔
      conjugate_function_strongDual f y < ⊤ := by
  first
  | exact _root_.mem_effective_domain_conjugate_function_strongDual
  | exact _root_.mem_effective_domain_conjugate_function_strongDual (f := f) (y := y)
  | solve | apply _root_.mem_effective_domain_conjugate_function_strongDual <;> assumption

#print axioms recovered_2

theorem recovered_3 (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_strongDual f) ∧
      is_convex_function (conjugate_function_strongDual f) := by
  first
  | exact _root_.conjugateFunctionStrongDual_closedConvex
  | exact _root_.conjugateFunctionStrongDual_closedConvex (f := f)
  | solve | apply _root_.conjugateFunctionStrongDual_closedConvex <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_b6009ab47f871662674b6cec
