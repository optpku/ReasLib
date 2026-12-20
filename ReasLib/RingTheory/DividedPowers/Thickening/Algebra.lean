/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Thickening.Category

/-!
# The quotient algebra of a divided power thickening

For a divided power thickening of a ring `C` with thickening ring `B`,
`DividedPowerThickening.quotientAlgebra` equips the quotient of `B` by its
divided power ideal with a `C`-algebra structure. Its structure map comes
from the quotient identification carried by the thickening.
-/

@[expose] public section

universe u v

namespace DividedPowerThickening

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

/-- The `C`-algebra structure on the quotient of a divided-power thickening. -/
@[reducible]
noncomputable def quotientAlgebra
    (T : DividedPowerThickening.CRIS γ f hIC h_pC) :
    Algebra C (T.B ⧸ T.B.ideal) :=
  T.quotient.toAlgebra

end DividedPowerThickening
