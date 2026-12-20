/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.RingTheory.Localization.AtPrime.Int

/-!
# From integers localized at a prime to p-adic integers

For a prime `p`, every integer outside the ideal `(p)` has p-adic norm one
and maps to a unit in the ring of p-adic integers. The universal property of
localization therefore extends the integer cast to a ring homomorphism from
the localization of the integers at `(p)`.

This homomorphism makes the p-adic integers an algebra over the localization.
Reduction modulo `p` gives an algebra structure on `ZMod p` over the p-adic
integers, with structure map `PadicInt.toZMod`.
-/

@[expose] public section

noncomputable section

namespace PadicInt

/-- The canonical map `ℤ_(p) → ℤ_[p]`, sending a fraction with denominator outside `(p)`
to its image under `ℤ → ℤ_[p]`. -/
def fromLocalization (p : ℕ) [Fact p.Prime] : Int.LocalizationAtPrime p →+* ℤ_[p] :=
  let g : ℤ →+* ℤ_[p] := Int.castRingHom ℤ_[p]
  let hg : ∀ y : (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl, IsUnit (g y) :=
    fun y ↦
      PadicInt.isUnit_iff.mpr <|
        le_antisymm (PadicInt.norm_le_one (g y)) <|
          le_of_not_gt <|
            (PadicInt.norm_intCast_lt_one_iff :
                ‖(y.1 : ℤ_[p])‖ < 1 ↔ (p : ℤ) ∣ y.1).not.mpr <|
              (Ideal.mem_span_singleton :
                  y.1 ∈ Ideal.span {(p : ℤ)} ↔ (p : ℤ) ∣ y.1).not.mp y.2
  IsLocalization.lift hg

/-- The canonical `ℤ_(p)`-algebra structure on `ℤ_[p]`. -/
instance instAlgebraLocalizationAtPrime (p : ℕ) [Fact p.Prime] :
    Algebra (Int.LocalizationAtPrime p) ℤ_[p] :=
  (fromLocalization p).toAlgebra

/-- Reduction `ℤ_[p] → ZMod p` is the structure map of an algebra. -/
instance instAlgebraZMod (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (ZMod p) :=
  PadicInt.toZMod.toAlgebra

/-- The algebra map `ℤ_[p] → ZMod p` is `PadicInt.toZMod`. -/
theorem algebraMap_toZMod (p : ℕ) [Fact p.Prime] :
    algebraMap ℤ_[p] (ZMod p) = PadicInt.toZMod := rfl

end PadicInt
