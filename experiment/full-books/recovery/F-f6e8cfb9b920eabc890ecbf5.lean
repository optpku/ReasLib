import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f6e8cfb9b920eabc890ecbf5



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 3.6 is `source-facing` in the chapter subgradient API. The primitive owner object is
the pointwise set `subdifferential f x`; Definition 3.5 already identifies "subdifferentiable at
`x`" with the canonical proposition `(subdifferential f x).Nonempty`. This file therefore keeps
only the textbook point-domain `dom(∂ f)` together with the atomic membership and domain
consequence lemmas derived from that owner set. -/

/-  Definition 3.6: the domain of the subdifferential `dom(∂ f)` is the set of points where the
extended-real-valued function `f` is subdifferentiable, equivalently where `∂ f(x)` is nonempty. -/

def recovered_0 (f : E → EReal) : Set E :=
  {x | (subdifferential f x).Nonempty}

-- Proof sketch: unfold `subdifferential_domain`.
/-  Membership in `dom(∂ f)` means that the subdifferential at the point is nonempty. -/

example : @recovered_0 = @_root_.subdifferential_domain := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → EReal} {x : E} :
    x ∈ subdifferential_domain f ↔ (subdifferential f x).Nonempty := by
  first
  | exact _root_.mem_subdifferential_domain
  | exact _root_.mem_subdifferential_domain (f := f) (x := x)
  | solve | apply _root_.mem_subdifferential_domain <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → EReal} :
    subdifferential_domain f ⊆ effective_domain f := by
  first
  | exact _root_.subdifferential_domain_subset_effective_domain
  | exact _root_.subdifferential_domain_subset_effective_domain (f := f)
  | solve | apply _root_.subdifferential_domain_subset_effective_domain <;> assumption

#print axioms recovered_2
end



end Recovery_F_f6e8cfb9b920eabc890ecbf5
