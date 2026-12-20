/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.DividedPowers.Extension

/-!
# Transporting divided powers along an equality of ideals

Given ideals `J` and `K` of a commutative semiring, a proof that `J = K`
identifies the types of divided-power structures on them.
`DividedPowers.dividedPowers_ofIdealEq` transports a structure on `J` to one
on `K` using that equality.
-/

@[expose] public section
noncomputable section
universe u v
namespace DividedPowers
variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)

/-- Transport divided powers along an equality of ideals. -/
def dividedPowers_ofIdealEq {R : Type u} [CommSemiring R] {J K : Ideal R}
    (h : J = K) (γ : DividedPowers J) : DividedPowers K :=
  h ▸ γ

end DividedPowers
