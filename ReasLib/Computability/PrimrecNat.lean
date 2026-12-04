/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

module

public import Mathlib.Computability.Primrec.Basic

/-!
# Primitive recursive exponentiation

Natural-number exponentiation is primitive recursive as a function of the base and
exponent. `Primrec.nat_pow` obtains the two-argument formulation by unpairing
Mathlib's `Nat.Primrec.pow`.
-/

@[expose] public section

namespace Primrec

/-- Exponentiation of natural numbers is primitive recursive. -/
theorem nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

end Primrec
