module
public import Mathlib.Data.EReal.Basic

-- Declarations for this item will be appended below by the statement pipeline.

@[expose] public section Definition2_8

universe u

variable {E : Type u} [AddCommGroup E]

/-- Definition 2.8: the infimal convolution of two extended-real-valued functions is the
pointwise infimum of the translates `u ↦ h1 u + h2 (x - u)`. -/
public noncomputable def infimal_convolution (h1 h2 : E → EReal) : E → EReal :=
  fun x ↦ ⨅ u : E, h1 u + h2 (x - u)

-- Textbook notation for infimal convolution.
infixl:70 " □ " => infimal_convolution

-- Proof sketch: unfold `infimal_convolution`; the statement is the defining equation of the
-- pointwise infimum over all decompositions `x = u + (x - u)`.
/-- Evaluating the infimal convolution at `x` gives the infimum of `h1 u + h2 (x - u)` over
all `u : E`. -/
public lemma infimal_convolution_apply (h1 h2 : E → EReal) (x : E) :
    (h1 □ h2) x = ⨅ u : E, h1 u + h2 (x - u) := rfl

end Definition2_8
