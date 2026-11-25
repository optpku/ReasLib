module

public import Mathlib.Data.EReal.Operations

@[expose] public section

/-- The inverse of an EReal-valued bifunction, formed by reversing its arguments and
negating its value pointwise. -/
noncomputable def bifunctionInverse
    {U X : Type*} (F : U → X → EReal) : X → U → EReal :=
  fun x u => -F u x

end
