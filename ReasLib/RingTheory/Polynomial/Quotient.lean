module

public import Mathlib.RingTheory.AdjoinRoot

public section

namespace Polynomial

variable {𝕜 : Type*} [Field 𝕜]

/--
The quotient `𝕜[X] ⧸ (P)` is finite-dimensional over `𝕜` for every nonzero polynomial `P`.
A power basis is obtained using the monic associate of `P`.
-/
theorem finiteDimensional_quotient_span_of_ne_zero (P : Polynomial 𝕜) (hP0 : P ≠ 0) :
    FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ Ideal.span ({P} : Set (Polynomial 𝕜))) := by
  exact (AdjoinRoot.powerBasis hP0).finite

end Polynomial
