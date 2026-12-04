/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Cancelling a common power in a quotient

In a commutative group with zero, suppose two functions factor as a common
power of the argument times their respective residual functions. At every
nonzero argument, the quotient of the original values equals the quotient
of the residual values, since the common power is nonzero.
-/

public section

universe u

namespace Function

/- ReasLib/Algebra/GroupWithZero/PowerCancellation.lean: supplied source module
from DFP-ReasBook-4-32-1. -/
/-- Exact factorizations by a common power have equal residual and original quotients
away from zero. -/
theorem div_eq_div_of_eq_pow_mul {G : Type u} [CommGroupWithZero G] (a : ℕ)
    (N D Nres Dres : G → G) (hN : ∀ ε, N ε = ε ^ a * Nres ε)
    (hD : ∀ ε, D ε = ε ^ a * Dres ε) {ε : G} (hε : ε ≠ 0) :
    Nres ε / Dres ε = N ε / D ε := by
  -- The common power remains nonzero away from the base point.
  have hpow : ε ^ a ≠ 0 := pow_ne_zero a hε
  -- Rewrite to the factored form, then cancel the common nonzero factor.
  rw [hN ε, hD ε]
  exact (mul_div_mul_left (Nres ε) (Dres ε) hpow).symm

end Function
