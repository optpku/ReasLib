/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Smooth.AtPrime

@[expose] public section

/-!
# Singular Loci and Ideals

The nonsmooth locus of a morphism of affine schemes and the radical ideal
that cuts it out.

@stack 07C5
-/

universe u v w

namespace Algebra

open PrimeSpectrum

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The nonsmooth locus of `Spec(A) → Spec(R)`, consisting of primes where
`SmoothAtPrime R A` fails. -/
@[stacks 07C5 "nonsmooth locus"]
def nonsmoothLocus : Set (PrimeSpectrum A) := { q | ¬ SmoothAtPrime R A q }

/-- Definition 16.2.1: the singular ideal `H[A⁄R]` is the radical ideal cutting out the
nonsmooth locus of `Spec(A) → Spec(R)`. -/
@[stacks 07C5]
def singularIdeal : Ideal A :=
  vanishingIdeal (nonsmoothLocus R A)

end Algebra

namespace AlgHom

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The singular ideal of the target of an `R`-algebra map, relative to its induced
`A`-algebra structure. -/
abbrev singularIdeal (f : A →ₐ[R] B) : Ideal B :=
  @Algebra.singularIdeal A B _ _ f.toAlgebra

end AlgHom

namespace RingHom

variable (R : Type u) {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ] [Algebra R A]

/-- Situation 16.9.1: the singular ideal of an `R`-algebra `A`, transported
along a ring map `A → Λ` and made radical in the target. -/
@[stacks 07F7 "transported singular ideal"]
def singularIdealIn (g : A →+* Λ) : Ideal Λ :=
  Ideal.radical (Ideal.map g (Algebra.singularIdeal R A))

end RingHom

namespace AlgHom

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ] [Algebra R A] [Algebra R Λ]

/-- The singular ideal of `A` over `R`, transported along an `R`-algebra map and made radical
in its target. -/
@[stacks 07F7 "algebra-map singular ideal bridge"]
abbrev singularIdealIn (f : A →ₐ[R] Λ) : Ideal Λ :=
  RingHom.singularIdealIn R f.toRingHom

end AlgHom

namespace SingularIdealNotation

variable (R : Type u) (A : Type v) (Λ : Type w)
variable [CommRing R] [CommRing A] [CommRing Λ] [Algebra R A] [Algebra A Λ]

@[inherit_doc RingHom.singularIdealIn]
scoped notation:max "h(" A "⁄" R ", " Λ ")" =>
  RingHom.singularIdealIn R (algebraMap A Λ)

/-- Notation for the singular ideal of an `R`-algebra `A`. -/
scoped notation:max "H[" A "⁄" R "]" => Algebra.singularIdeal R A

end SingularIdealNotation

open scoped SingularIdealNotation

namespace Algebra

open PrimeSpectrum

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

end Algebra
