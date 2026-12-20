/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bundled local algebra homomorphisms

An explicit local algebra homomorphism packages an `R`-algebra homomorphism together with the
`IsLocalHom` condition. The map-level condition does not require local-ring structures or a
particular geometric construction.
-/

universe u v w x

namespace AlgHom

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommSemiring R] [Semiring A] [Semiring B]
variable [Algebra R A] [Algebra R B]

/-- An explicit `R`-algebra homomorphism whose underlying ring
homomorphism is local.  This is a data package rather than a typeclass: a
single pair of algebras can have many local algebra homomorphisms. -/
@[stacks 08HU "explicit local algebra map"]
structure Local where
  /-- The underlying algebra homomorphism. -/
  hom : A →ₐ[R] B
  /-- The underlying ring homomorphism reflects units. -/
  isLocal : IsLocalHom hom.toRingHom

end AlgHom

namespace AlgHom.Local

section Semiring

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommSemiring R] [Semiring A] [Semiring B]
variable [Algebra R A] [Algebra R B]

end Semiring

section Composition

variable {R : Type u} {A : Type v} {B : Type w} {C : Type x}
variable [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

end Composition

section Commutative

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommSemiring R] [CommSemiring A] [CommSemiring B]
variable [Algebra R A] [Algebra R B]

/-- The named, explicit `A`-algebra structure on `B` induced by a
local `R`-algebra map.  This is deliberately not an instance, since a pair of
rings can admit several such maps. -/
@[reducible, stacks 08HU "algebra structure induced by an explicit local map"]
def toAlgebra (f : AlgHom.Local (R := R) (A := A) (B := B)) : Algebra A B :=
  f.hom.toRingHom.toAlgebra

end Commutative

section RestrictScalars

variable {R : Type u} {S : Type v} {A : Type w} {B : Type x}
variable [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
variable [Algebra R S] [Algebra S A] [Algebra S B]
variable [Algebra R A] [Algebra R B]
variable [IsScalarTower R S A] [IsScalarTower R S B]

/-- Restriction along a scalar tower preserves an explicit local
algebra map.  Its localness proof is the same proof for the unchanged
underlying ring homomorphism. -/
@[stacks 08HU "restriction of an explicit local algebra map"]
def restrictScalars (f : AlgHom.Local (R := S) (A := A) (B := B)) :
    AlgHom.Local (R := R) (A := A) (B := B) where
  hom := f.hom.restrictScalars R
  isLocal := f.isLocal

end RestrictScalars

end AlgHom.Local
