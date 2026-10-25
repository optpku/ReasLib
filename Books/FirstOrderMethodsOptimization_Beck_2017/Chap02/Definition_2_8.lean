module
public import ReasLib.Analysis.Convex.InfimalConvolution

@[expose] public section Definition2_8

universe u

variable {E : Type u} [AddCommGroup E]

/- Definition 2.8: the infimal convolution of two extended-real-valued functions is the
pointwise infimum of the translates `u ↦ h1 u + h2 (x - u)`. -/
#check (infimal_convolution : (E → EReal) → (E → EReal) → E → EReal)

#check (infimal_convolution_apply : ∀ (h1 h2 : E → EReal) (x : E),
  infimal_convolution h1 h2 x = ⨅ u : E, h1 u + h2 (x - u))

end Definition2_8
