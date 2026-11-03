/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.IntegralClosure.Tame
public import ReasLib.FieldTheory.Galois.IntegralClosure.Tower.Inertia

@[expose] public section

/-!
# Tame characters in finite Galois towers

This file owns the functorial maps used to compare tame characters through an integral-closure
tower.  The residue-field map is always the canonical forward map; no inverse or chosen lift is
part of the API.

@stack 0BU7
@stack 0BU8
-/

universe u v w z

namespace integralClosure.Tower.Tame

open Ideal IsLocalRing

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
variable {M : Type z} [Field M] [Algebra A M] [Algebra K M] [Algebra L M]
  [IsScalarTower A K M] [IsScalarTower K L M] [IsScalarTower A L M]
  [FiniteDimensional K M] [IsGalois K M]

section Character

-- Proof strategy: unfold `ramificationPower` and apply `rootsOfUnity.powMap_coe_apply` to
-- `integralClosure.Tower.ramificationIdxIn_dvd`.

-- Proof strategy: ext an upper inertia element and coerce both roots of unity to residue-field
-- units. Rewrite the characters by `integralClosure.Tame.character_coe_apply`, restriction by
-- `integralClosure.Tower.inertiaHom_apply`, residue transport by `residueMap_algebraMap`, and the
-- right side by `ramificationPower_coe_apply`; the remaining equality is the tower formula for
-- the cotangent determinant (equivalently the compatible-uniformizer calculation).

-- Proof strategy: apply `DFunLike.congr_fun` to `character_naturality r` and reduce both
-- `MonoidHom.comp` evaluations.

-- Proof strategy: ext a tame quotient class and use `QuotientGroup.mk'_surjective` to choose an
-- inertia representative. Rewrite the induced restriction with `tameInertiaHom_mk`, both
-- quotient characters with `integralClosure.Tame.quotientHom_mk`, and finish with
-- `character_naturality_apply`.

end Character

section Scaled

-- Proof strategy: unfold `tamePower` and apply `rootsOfUnity.powMap_coe_apply` to
-- `integralClosure.Tower.tameInertiaCard_dvd`.

-- Proof strategy: unfold `baseScaledCharacter`, `scaledCharacter`, and `tamePower`. Combine
-- `character_naturality` with `rootsOfUnity.powMap_comp`; the exponent identity follows from the
-- ramification-index/tame-card factorizations and the divisibilities used to define the three
-- power maps.

-- Proof strategy: apply `DFunLike.congr_fun` to `scaledCharacter_naturality r` and simplify the
-- evaluations of the two composed monoid homomorphisms.

-- Proof strategy: ext a quotient class, choose an inertia representative with
-- `QuotientGroup.mk'_surjective`, and rewrite by `tameInertiaHom_mk` and
-- `integralClosure.Tame.scaledQuotientMap_mk`; the resulting pointwise equality is
-- `scaledCharacter_naturality_apply`.

end Scaled

end integralClosure.Tower.Tame
