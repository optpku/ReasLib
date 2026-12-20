/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.RingTheory.Localization.Module
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Localization.AtPrime.Map
public import ReasLib.RingTheory.Localization.Away.Relative

/-!
# Universally injective maps over a localization

This file contains base-change comparisons for tensor-stable injectivity over localizations and
predicates for principal localization along a base ring and localization at a base prime.

@stack 05CL
-/

@[expose] public section

universe u v w x z

variable {R : Type u} [CommRing R]

namespace LinearMap.UniversallyInjective

variable {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable {M' : Type x} [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

/-- Universal injectivity of an `A`-linear map viewed over the base ring `R`.

The restricted module and scalar-tower structures are canonical once the algebra `R → A` is
fixed, but are kept inside this predicate so callers do not have to rebuild them locally. -/
@[stacks 05CL "universal injectivity over a base ring"]
def overBase (f : M →ₗ[A] M') : Prop :=
  -- Local instance justification (instance diamond): restriction structures are canonical for
  -- this selected algebra, but registering them globally would create competing scalar towers.
  letI : Module R M := Module.restrictScalars R A M
  letI : Module R M' := Module.restrictScalars R A M'
  letI : IsScalarTower R A M := IsScalarTower.restrictScalars R A M
  letI : IsScalarTower R A M' := IsScalarTower.restrictScalars R A M'
  LinearMap.UniversallyInjective.{u, w, x, z} (f.restrictScalars R)

end LinearMap.UniversallyInjective

namespace LinearMap.UniversallyInjective.Localization

variable {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable {M' : Type x} [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

end LinearMap.UniversallyInjective.Localization

namespace LinearMap.UniversallyInjective

variable {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module S M]
variable {N : Type x} [AddCommGroup N] [Module S N]

/-- Universal injectivity over `Localization.AtPrime p.asIdeal` of the localization of an
`S`-linear map at the image of the prime-complement submonoid of `p`. -/
noncomputable def atBasePrime (phi : M →ₗ[S] N) (p : PrimeSpectrum R) : Prop :=
  let T := Submonoid.map (algebraMap R S) p.asIdeal.primeCompl
  -- Local instance justification (instance diamond): algebra action selected by the base map and prime.
  letI : Algebra (Localization.AtPrime p.asIdeal) (Localization T) :=
    (Localization.AtPrime.map (algebraMap R S) p.asIdeal).toAlgebra
  -- Local instance justification (instance diamond): source action restricted along the base-prime map.
  letI : Module (Localization.AtPrime p.asIdeal) (LocalizedModule T M) :=
    Module.restrictScalars (Localization.AtPrime p.asIdeal) (Localization T)
      (LocalizedModule T M)
  -- Local instance justification (instance diamond): target action restricted along the base-prime map.
  letI : Module (Localization.AtPrime p.asIdeal) (LocalizedModule T N) :=
    Module.restrictScalars (Localization.AtPrime p.asIdeal) (Localization T)
      (LocalizedModule T N)
  -- Local instance justification (instance diamond): source tower induced by the base-prime map.
  letI : IsScalarTower (Localization.AtPrime p.asIdeal) (Localization T)
      (LocalizedModule T M) :=
    IsScalarTower.restrictScalars (Localization.AtPrime p.asIdeal) (Localization T)
      (LocalizedModule T M)
  -- Local instance justification (instance diamond): target tower induced by the base-prime map.
  letI : IsScalarTower (Localization.AtPrime p.asIdeal) (Localization T)
      (LocalizedModule T N) :=
    IsScalarTower.restrictScalars (Localization.AtPrime p.asIdeal) (Localization T)
      (LocalizedModule T N)
  LinearMap.UniversallyInjective.{u, max v w, max v x, z}
    ((LocalizedModule.map T phi).restrictScalars (Localization.AtPrime p.asIdeal))

end LinearMap.UniversallyInjective
