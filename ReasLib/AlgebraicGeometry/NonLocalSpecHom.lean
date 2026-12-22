/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.StalkToField
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# A non-local ringed-space morphism from `Spec ℚ` to `Spec ℤ`

The constant map to the closed point `(2)` is induced by the localization map
`ℤ_(2) → ℚ`. It is a morphism of ringed spaces but not a morphism of schemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace AlgebraicGeometry.NonLocalSpecHom

/-- The closed point of `Spec ℤ` corresponding to the prime ideal `(2)`. -/
def twoPoint : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (two_ne_zero : (2 : ℤ) ≠ 0)).mpr Int.prime_two⟩

/-- The stalk homomorphism at `(2)` induced by the inclusion of integers into
the rational numbers through localization. -/
def stalkHom : (Spec (.of ℤ)).presheaf.stalk twoPoint ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom
    ((IsLocalization.lift (g := algebraMap ℤ ℚ)
        (fun y : twoPoint.asIdeal.primeCompl =>
          isUnit_iff_ne_zero.mpr
            (Int.cast_ne_zero.mpr
              (ne_of_mem_of_not_mem twoPoint.asIdeal.zero_mem y.2).symm))).comp
      (StructureSheaf.stalkIso ℤ twoPoint).symm.toRingHom)

end AlgebraicGeometry.NonLocalSpecHom
