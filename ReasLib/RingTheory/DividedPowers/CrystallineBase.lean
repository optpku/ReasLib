/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Crystalline bases

For a prime `p`, let `A` be a `ℤ₍ₚ₎`-algebra and let `I` be an ideal of `A`
equipped with divided powers. A ring homomorphism `f : A →+* C` satisfies
`DividedPowers.IsCrystallineBase` when it kills `I` and the image of `p` in `C`
is nilpotent.
-/

@[expose] public section

universe u v

namespace DividedPowers

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- A divided-power ideal map is a crystalline base when it is annihilated by the map and
the image of the chosen prime is nilpotent in the target. -/
def IsCrystallineBase (p : ℕ) [Fact (Nat.Prime p)] (γ : DividedPowers I)
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
    {C : Type v} [CommRing C] (f : A →+* C) : Prop :=
  Ideal.map f I = (⊥ : Ideal C) ∧ IsNilpotent (p : C)

end DividedPowers
