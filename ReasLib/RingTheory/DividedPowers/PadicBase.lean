/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.RingTheory.AdicCompletion.PrimeLocal

@[expose] public section

open CategoryTheory CategoryTheory.Limits DividedPowers

universe u

namespace DividedPowers.PadicBase

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [IsAdicComplete (Ideal.span {(p : A)}) A]
variable {I : Ideal A} (γ : DividedPowers I)
variable (hp : IsNilpotent (Ideal.Quotient.mk I (p : A)))

include hp in
/-- The image of the integer prime is nilpotent in the closed fibre ring. -/
theorem quotientPrimeNilpotent : IsNilpotent (p : A ⧸ I) := by
  simpa using hp

end DividedPowers.PadicBase
