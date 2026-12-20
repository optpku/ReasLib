/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope
public import ReasLib.RingTheory.Localization.AtPrime.Int
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Finite quotients for divided-power envelopes

For an `A`-algebra `P` and a prime `p`, the stage at exponent `e` is the
quotient `P / p^e P`. This module defines the image of an ideal `J` in that
quotient and the structure map from `A`, obtained by composing the algebra map
with the quotient projection.
-/

@[expose] public section

universe u

namespace DividedPowers.PAdic

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (A P : Type u) [CommRing A] [CommRing P]
variable (I : Ideal A) (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable [Algebra A P]
variable (J : Ideal P)

/-- The finite quotient `P_e = P / p^e P`. -/
abbrev quotient (e : ℕ) : Type u := P ⧸ Ideal.span {((p : P) ^ e)}

/-- The image `J_e` of `J` in the finite quotient `P_e`. -/
def stageIdeal (e : ℕ) : Ideal (quotient p P e) :=
  Ideal.map (Ideal.Quotient.mk (Ideal.span {((p : P) ^ e)})) J

/-- The structure map `A →+* P_e` induced by the quotient map. -/
def stageMap (e : ℕ) : A →+* quotient p P e :=
  (Ideal.Quotient.mk (Ideal.span {((p : P) ^ e)})).comp (algebraMap A P)

end DividedPowers.PAdic
