/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.AlgHom.Factorisation

@[expose] public section

/-!
# Flat finite-type factorisations of algebra homomorphisms

This file attaches flatness and finite type to the source leg of the
arbitrary-universe factorisation owner `AlgHom.Factorisation.Through`.
Properties are stored on the algebra map, so the construction does not create
a second algebra structure on the midpoint.
-/

universe u v w x

namespace AlgHom.Factorisation

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable {f : A →ₐ[R] B}

/-- An arbitrary-universe factorisation whose source leg is flat and of
finite type. -/
@[stacks 0BJ2 "flat finite-type algebra-map factorisation"]
structure FlatFiniteType (f : A →ₐ[R] B) where
  /-- The intermediate algebra. -/
  mid : Type x
  /-- The commutative-ring structure on the intermediate algebra. -/
  instCommRing : CommRing mid
  /-- The base-algebra structure on the intermediate algebra. -/
  instAlgebra : Algebra R mid
  /-- The underlying arbitrary-universe triangle. -/
  base : Through f mid
  /-- The source leg is flat. -/
  flat : base.fromSource.toRingHom.Flat
  /-- The source leg is of finite type. -/
  finiteType : base.fromSource.FiniteType

attribute [instance] FlatFiniteType.instCommRing FlatFiniteType.instAlgebra

namespace FlatFiniteType

/-- Attach flatness and finite type to an existing arbitrary-universe
factorisation. -/
def of {M : Type x} [CommRing M] [Algebra R M] (F : Through f M)
    (flat : F.fromSource.toRingHom.Flat)
    (finiteType : F.fromSource.FiniteType) : FlatFiniteType.{u, v, w, x} f where
  mid := M
  instCommRing := inferInstance
  instAlgebra := inferInstance
  base := F
  flat := flat
  finiteType := finiteType

/-- Build a flat finite-type factorisation directly from its two maps and
their mathematical properties. -/
def ofMaps {M : Type x} [CommRing M] [Algebra R M]
    (fromSource : A →ₐ[R] M) (toTarget : M →ₐ[R] B)
    (factor : toTarget.comp fromSource = f)
    (flat : fromSource.toRingHom.Flat) (finiteType : fromSource.FiniteType) :
    FlatFiniteType.{u, v, w, x} f :=
  FlatFiniteType.of (Through.ofMaps fromSource toTarget factor) flat finiteType

/-- The source map of a flat finite-type factorisation. -/
abbrev fromSource (F : FlatFiniteType.{u, v, w, x} f) : A →ₐ[R] F.mid :=
  F.base.fromSource

/-- The target map of a flat finite-type factorisation. -/
abbrev toTarget (F : FlatFiniteType.{u, v, w, x} f) : F.mid →ₐ[R] B :=
  F.base.toTarget

section OfId

variable {T : Type w} [CommRing T] [Algebra R T]

end OfId

end FlatFiniteType

end AlgHom.Factorisation
