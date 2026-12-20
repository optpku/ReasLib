/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# Finite-dimensional polynomial quotients

For a field `𝕜` and a nonzero polynomial `P`, the quotient `𝕜[X] ⧸ (P)` is
finite-dimensional over `𝕜`. The proof uses the power basis of the residue class
of `X` supplied by `AdjoinRoot.powerBasis`.
-/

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
