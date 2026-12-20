/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import ReasLib.LinearAlgebra.TensorProduct.Surjective
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local and residue-fiber loci of linear maps

For a map `φ : M →ₗ[R] N`, the intrinsic owner of its local-surjectivity locus
is the complement of the support of the cokernel `N ⧸ φ.range`.  The residue
fiber is exposed through Mathlib's `LinearMap.baseChange` and `Ideal.Fiber`;
the older right-tensor presentation is retained only as a bridge theorem.

@stack 05GE
@stack 05GF
@stack 00O0
-/

@[expose] public section

universe u v w

open PrimeSpectrum

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- `φ` is surjective at `p` when its canonical localization at `p` is surjective. -/
@[stacks 05GE "localized surjectivity at a prime"]
abbrev IsSurjectiveAt (φ : M →ₗ[R] N) (p : PrimeSpectrum R) : Prop :=
  Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl φ)

/-- The set of primes where a linear map becomes surjective after localization. -/
@[stacks 05GE "localized surjectivity locus"]
def surjectiveLocus (φ : M →ₗ[R] N) : Set (PrimeSpectrum R) :=
  {p | φ.IsSurjectiveAt p}

/-- `φ` is fiber-surjective at `p` when its canonical residue-field base change is surjective. -/
@[stacks 05GE "residue-fiber surjectivity at a prime"]
abbrev IsFiberSurjectiveAt (φ : M →ₗ[R] N) (p : PrimeSpectrum R) : Prop :=
  Function.Surjective (φ.baseChange p.asIdeal.ResidueField)

/-- `φ` is injective at `p` when its canonical localization at `p` is injective. -/
@[stacks 05GF "localized injectivity at a prime"]
abbrev IsInjectiveAt (φ : M →ₗ[R] N) (p : PrimeSpectrum R) : Prop :=
  Function.Injective (LocalizedModule.map p.asIdeal.primeCompl φ)

/-- The set of primes where a linear map becomes injective after localization. -/
@[stacks 05GF "localized injectivity locus"]
def injectiveLocus (φ : M →ₗ[R] N) : Set (PrimeSpectrum R) :=
  {p | φ.IsInjectiveAt p}

/-- `φ` is bijective at `p` when its canonical localization at `p` is bijective. -/
@[stacks 05GF "localized bijectivity at a prime"]
abbrev IsBijectiveAt (φ : M →ₗ[R] N) (p : PrimeSpectrum R) : Prop :=
  Function.Bijective (LocalizedModule.map p.asIdeal.primeCompl φ)

/-- The set of primes where a linear map becomes bijective after localization. -/
@[stacks 05GF "localized bijectivity locus"]
def bijectiveLocus (φ : M →ₗ[R] N) : Set (PrimeSpectrum R) :=
  {p | φ.IsBijectiveAt p}

/-- `φ` is fiber-injective at `p` when its canonical residue-field base change is injective. -/
@[stacks 00O0 "residue-fiber injectivity at a prime"]
abbrev IsFiberInjectiveAt (φ : M →ₗ[R] N) (p : PrimeSpectrum R) : Prop :=
  Function.Injective (φ.baseChange p.asIdeal.ResidueField)

/-- The set of primes where the residue-field fiber map of `φ` is injective. -/
@[stacks 00O0 "residue-fiber injectivity locus"]
def fiberInjectiveLocus (φ : M →ₗ[R] N) : Set (PrimeSpectrum R) :=
  {p | φ.IsFiberInjectiveAt p}

/-- `φ` is fiber-bijective at `p` when its canonical residue-field base change is bijective. -/
@[stacks 00O0 "residue-fiber bijectivity at a prime"]
abbrev IsFiberBijectiveAt (φ : M →ₗ[R] N) (p : PrimeSpectrum R) : Prop :=
  Function.Bijective (φ.baseChange p.asIdeal.ResidueField)

/-- The set of primes where the residue-field fiber map of `φ` is bijective. -/
@[stacks 00O0 "residue-fiber bijectivity locus"]
def fiberBijectiveLocus (φ : M →ₗ[R] N) : Set (PrimeSpectrum R) :=
  {p | φ.IsFiberBijectiveAt p}

/-- The set of primes where the residue-field fiber map of `φ` is surjective. -/
@[stacks 05GE "residue-fiber surjectivity locus"]
def fiberSurjectiveLocus (φ : M →ₗ[R] N) : Set (PrimeSpectrum R) :=
  {p | φ.IsFiberSurjectiveAt p}

section FiniteProjective

variable [Module.Finite R M] [Module.Projective R M]
variable [Module.Finite R N] [Module.Projective R N]

end FiniteProjective

end LinearMap
