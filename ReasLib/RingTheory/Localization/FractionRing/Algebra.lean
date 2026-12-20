/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Induced algebra structures on fraction fields

This leaf owns the canonical algebra structure on fraction fields induced by
an injective map of domains. The structure is deliberately a named value, not
a global instance, because `FractionRing.liftAlgebra` can create algebra
diamonds in ambient typeclass search.
-/

@[expose] public section

namespace FractionRing

universe u v w

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S]

/-- The fraction-field algebra structure induced by an injective algebra map
of domains. -/
@[stacks 07ND "fraction-field algebra from an injective map"]
noncomputable abbrev algebraOfInjective (hinj : Function.Injective (algebraMap R S)) :
    Algebra (FractionRing R) (FractionRing S) :=
  -- Local instance justification (proof-local temporary data): `liftAlgebra` needs the
  -- Prop-valued faithful-action witness determined by `hinj` during this construction only.
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  FractionRing.liftAlgebra R (FractionRing S)

section Transport

variable {R : Type u} {K : Type v} {L : Type w}
variable [CommRing R] [IsDomain R]
variable [CommRing K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

end Transport

section Model

variable {A : Type u} {B : Type v} {L : Type w}
variable [CommRing A] [CommRing B] [CommRing L]
variable [Algebra (FractionRing A) L] [Algebra B L] [IsFractionRing B L]

/-- Transport the `FractionRing A`-algebra structure on a chosen fraction-field model `L` back to
`FractionRing B`. This is a named non-instance because it depends on the chosen
model `L`. -/
@[stacks 07ND "fraction-field model scalar transport"]
noncomputable abbrev algebraOfModel : Algebra (FractionRing A) (FractionRing B) :=
  ((FractionRing.algEquiv B L).symm.toRingHom.comp
    (algebraMap (FractionRing A) L)).toAlgebra

end Model

section ModelTower

variable {A : Type u} {B : Type v} {L : Type w}
variable [CommRing A] [CommRing B] [CommRing L]
variable [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L]
variable [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
variable [IsFractionRing B L]

end ModelTower

end FractionRing
