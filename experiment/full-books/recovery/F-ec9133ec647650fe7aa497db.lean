import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ec9133ec647650fe7aa497db



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/-  The finite domain of an extended-real-valued function consists of the points in the owner
`effective_domain` whose value is also not `⊥`. -/

def recovered_0 (f : E → EReal) : Set E :=
  {x | x ∈ effective_domain f ∧ f x ≠ ⊥}

/-  Membership in the finite domain means belonging to the owner `effective_domain` and avoiding
`⊥`. -/

example : @recovered_0 = @_root_.finite_domain := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → EReal} {x : E} :
    x ∈ finite_domain f ↔ x ∈ effective_domain f ∧ f x ≠ ⊥ := by
  first
  | exact _root_.mem_finite_domain
  | exact _root_.mem_finite_domain (f := f) (x := x)
  | solve | apply _root_.mem_finite_domain <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → EReal} (h_ne_bot : ∀ x, f x ≠ ⊥) :
    finite_domain f = effective_domain f := by
  first
  | exact _root_.finite_domain_eq_effective_domain
  | exact _root_.finite_domain_eq_effective_domain (f := f) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.finite_domain_eq_effective_domain <;> assumption

#print axioms recovered_2
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  Definition 3.10: an extended-real-valued function is differentiable at `x` when `x` lies in
the interior of its finite domain and the real-valued restriction `y ↦ (f y).toReal` is
differentiable there. -/

def recovered_3 (f : E → EReal) (x : E) : Prop :=
  x ∈ interior (finite_domain f) ∧
    DifferentiableAt ℝ (fun y ↦ (f y).toReal) x

-- Proof sketch: Fréchet differentiability of `y ↦ (f y).toReal` is, by definition, existence of a
-- continuous linear derivative. The chapter-specific content is only the common hypothesis
-- `x ∈ interior (finite_domain f)`, so the witness theorem should expose the owner predicate
-- `HasFDerivAt` directly rather than a parallel local wrapper.
/-  A function is differentiable at `x` exactly when its real-valued restriction has a Fréchet
derivative there, together with the finite-domain interior condition from Definition 3.10. -/

example : @recovered_3 = @_root_.is_differentiable_at := rfl
#print axioms recovered_3

theorem recovered_4 {f : E → EReal} {x : E} :
    is_differentiable_at f x ↔
      ∃ g : StrongDual ℝ E,
        x ∈ interior (finite_domain f) ∧
          HasFDerivAt (fun y ↦ (f y).toReal) g x := by
  first
  | exact _root_.is_differentiable_at_iff_exists_hasFDerivAt
  | exact _root_.is_differentiable_at_iff_exists_hasFDerivAt (f := f) (x := x)
  | solve | apply _root_.is_differentiable_at_iff_exists_hasFDerivAt <;> assumption

#print axioms recovered_4
end



end Recovery_F_ec9133ec647650fe7aa497db
