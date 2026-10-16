import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_729916cf973a83524aa40fa7



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 4.1 is `source-facing`: it introduces the Fenchel conjugate itself. In Chapter 4,
this file is also the `core/canonical` owner for that construction, so downstream files should
reuse `conjugate_function` rather than restating the same supremum formula under parallel local
names. The only primitive data here is the conjugate function; its evaluation formula is derived
API. -/

/-  Definition 4.1: the conjugate function `f*` of an extended-real-valued function `f` is the
extended-real-valued function on the dual space `E* = Module.Dual ℝ E` sending `y` to the
supremum of the values `y x - f x` over all `x : E`. This is the canonical `EReal` formulation
of the textbook formula (4.1). -/

noncomputable def recovered_0 (f : E → EReal) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup (Set.range fun x : E ↦ (y x : EReal) - f x)

/-  Evaluating the conjugate function at `y` gives the supremum of the dual pairing minus `f`
over all points of `E`. -/

example : @recovered_0 = @_root_.conjugate_function := rfl
#print axioms recovered_0

theorem recovered_1 (f : E → EReal) (y : Module.Dual ℝ E) :
    conjugate_function f y = sSup (Set.range fun x : E ↦ (y x : EReal) - f x) := by
  first
  | exact _root_.conjugate_function_apply
  | solve | apply _root_.conjugate_function_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  The primal-space view of the Fenchel conjugate, obtained by evaluating the Chapter 4 owner
`conjugate_function` along the Riesz map `toDualMap ℝ E : E → E*`. -/

noncomputable abbrev recovered_2 (f : E → EReal) : E → EReal :=
  fun x ↦ conjugate_function f (toDualMap ℝ E x)


example : @recovered_2 = @_root_.conjugate_function_primal := rfl
#print axioms recovered_2
end

/-  Textbook postfix notation for the primal-space Fenchel conjugate. -/

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Evaluating `f∗` at `x` is the same as evaluating `conjugate_function f` at the dual vector
corresponding to `x`. -/

theorem recovered_3 (f : E → EReal) (x : E) :
    (f∗) x = conjugate_function f (toDualMap ℝ E x) := by
  first
  | exact _root_.conjugate_function_primal_apply
  | solve | apply _root_.conjugate_function_primal_apply <;> assumption

#print axioms recovered_3
end



end Recovery_F_729916cf973a83524aa40fa7
