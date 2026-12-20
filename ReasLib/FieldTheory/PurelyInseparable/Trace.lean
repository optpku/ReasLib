/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Kähler differentials for purely inseparable traces

For `S = R[X]/(X ^ p - a)` with `R` a `ℤ/pℤ`-algebra, the module defines the
`S`-linear map sending `s` to `s • dx`, where `x` is the adjoined root and
`dx` is its relative Kähler differential over `R`. It also constructs the
`R`-linear map on relative Kähler differentials induced by an arbitrary
`R`-algebra homomorphism.
-/

@[expose] public section

open Module Polynomial

universe u v w

namespace PurelyInseparableTrace

/-- The inverse coordinate map sends `s` to `s • dx`. -/
noncomputable def differentialInverse (p : ℕ) (R : Type u)
    [CommRing R] [Algebra (ZMod p) R] (a : R) :
    AdjoinRoot (X ^ p - C a) →ₗ[AdjoinRoot (X ^ p - C a)]
      KaehlerDifferential R (AdjoinRoot (X ^ p - C a)) :=
  (Algebra.lsmul (AdjoinRoot (X ^ p - C a)) (AdjoinRoot (X ^ p - C a)) _).toLinearMap.flip
    (KaehlerDifferential.D R (AdjoinRoot (X ^ p - C a))
      (AdjoinRoot.root (X ^ p - C a)))

/-- The map on relative Kähler differentials induced by an `R`-algebra homomorphism. -/
noncomputable def mapOfAlgHom {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) : KaehlerDifferential R A →ₗ[R] KaehlerDifferential R B :=
  -- Local instance justification (noncanonical choice): `φ` selects the `A`-algebra structure on `B`, while distinct `R`-algebra maps can induce competing choices.
  letI : Algebra A B := φ.toRingHom.toAlgebra
  -- Local instance justification (instance diamond): this tower proof belongs to the `A`-algebra structure selected by `φ`, so a global instance could select another map.
  letI : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  (KaehlerDifferential.map R R A B).restrictScalars R

end PurelyInseparableTrace
