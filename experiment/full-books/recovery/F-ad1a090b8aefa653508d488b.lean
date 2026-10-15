import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ad1a090b8aefa653508d488b



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E]

/-  Definition 2.8: the infimal convolution of two extended-real-valued functions is the
pointwise infimum of the translates `u ↦ h1 u + h2 (x - u)`. -/

noncomputable def recovered_0 (h1 h2 : E → EReal) : E → EReal :=
  fun x ↦ ⨅ u : E, h1 u + h2 (x - u)

-- Textbook notation for infimal convolution.

-- Proof sketch: unfold `infimal_convolution`; the statement is the defining equation of the
-- pointwise infimum over all decompositions `x = u + (x - u)`.
/-  Evaluating the infimal convolution at `x` gives the infimum of `h1 u + h2 (x - u)` over
all `u : E`. -/

example : @recovered_0 = @_root_.infimal_convolution := rfl
#print axioms recovered_0

lemma recovered_1 (h1 h2 : E → EReal) (x : E) :
    (h1 □ h2) x = ⨅ u : E, h1 u + h2 (x - u) := by
  first
  | exact _root_.infimal_convolution_apply
  | solve | apply _root_.infimal_convolution_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_ad1a090b8aefa653508d488b
