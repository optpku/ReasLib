/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Notation.Defs

/-!
# Signed letters for free-group words

A signed letter pairs a basis letter with a Boolean exponent sign.
Inversion flips the sign and keeps the basis letter fixed, so inverting
twice gives the original signed letter.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

@[expose] public section

universe u

/-- A signed letter consists of a basis letter together with its Boolean exponent sign. -/
abbrev SignedLetter (X : Type u) := X × Bool

namespace SignedLetter

variable {X : Type u}

/-- Inverting a signed letter toggles its sign and leaves the basis letter fixed. -/
def inv (x : SignedLetter X) : SignedLetter X :=
  (x.1, !x.2)

/-- The inverse of a signed letter is obtained by toggling its exponent sign. -/
instance instInv : Inv (SignedLetter X) :=
  ⟨inv⟩

/-- The inverse preserves the basis letter and negates the Boolean sign. -/
@[simp] theorem inv_def (x : SignedLetter X) : x⁻¹ = (x.1, !x.2) :=
  rfl

/-- Inverting a signed letter twice returns the original signed letter. -/
@[simp] theorem inv_inv (x : SignedLetter X) : x⁻¹⁻¹ = x := by
  cases x
  simp

end SignedLetter
