/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Category.Ring.Constructions
public import ReasLib.RingTheory.DividedPowers.Category
public import ReasLib.RingTheory.RingHom.Quotient
public import ReasLib.RingTheory.DividedPowers.Thickening

/-!
# Objects of the affine crystalline category

`DividedPowerThickening.CRIS` is the type of affine divided-power thickenings
over fixed data `A →+* C). The map to `C` kills the divided-power ideal of
`A`, and the chosen prime is nilpotent in `C` and in each thickening ring.
Each object carries a divided-power base map and a map from `C` to its
quotient by the divided-power ideal, with the two maps from `A` to that
quotient agreeing.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace DividedPowerThickening

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

namespace Hom

variable {hIC : Ideal.map f I = (⊥ : Ideal C)}
variable {h_pC : IsNilpotent (p : C)}

end Hom

/-- The category of affine divided-power thickenings in the fixed setup. -/
abbrev CRIS := DividedPowerThickening p A I γ C f hIC h_pC

namespace Cris

end Cris

end DividedPowerThickening
