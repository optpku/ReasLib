import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dbb35311f73002d6893d6b00



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/-  Definition 2.1: The effective domain of an extended real-valued function `f : E → EReal` is
the set of points where `f` takes a finite value, equivalently where `f x < ∞`. -/

def recovered_0 (f : E → EReal) : Set E := {x | f x < ⊤}

-- Proof sketch: Unfold `effective_domain`; membership in the defining set is exactly the
-- inequality `f x < ⊤`.
/-  A point belongs to the effective domain exactly when the function value is strictly less than
`∞`. -/

example : @recovered_0 = @_root_.effective_domain := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 {f : E → EReal} {x : E} :
    x ∈ effective_domain f ↔ f x < ⊤ := by
  first
  | exact _root_.mem_effective_domain
  | solve | apply _root_.mem_effective_domain <;> assumption

#print axioms recovered_1
end



end Recovery_F_dbb35311f73002d6893d6b00
