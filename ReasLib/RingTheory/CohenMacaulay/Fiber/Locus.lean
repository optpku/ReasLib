/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.RingTheory.CohenMacaulay.Locus
public import ReasLib.RingTheory.KrullDimension.Relative
public import ReasLib.RingTheory.RingHom.Fiber.FiniteType
public import ReasLib.RingTheory.RingHom.Fiber.Local
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohen--Macaulay loci of fibers

@stack 00RH
@stack 00RI

This leaf owns the locus on an affine target where its residue-field local
fiber is Cohen--Macaulay.  The exact-relative-dimension refinement is a
separate set owner, so topology and base-change results can use it without
repeating a raw intersection of predicates.
-/

universe u v

namespace PrimeSpectrum

section

variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S]

/-- The locus in `Spec(S)` where the local ring of the residue-field fiber of `S/R` is
Cohen--Macaulay. -/
@[stacks 00RH "Cohen-Macaulay fiber locus"]
def cohenMacaulayFiberLocus : Set (PrimeSpectrum S) :=
  {q |
    @Module.CohenMacaulay (fiberLocalRingAt R S q) _ _ _
      (fiberLocalRingAt R S q) _ Semiring.toModule}

/-- Membership in `cohenMacaulayFiberLocus R S` is Cohen--Macaulayness of the corresponding
local fiber ring. -/
@[stacks 00RH "membership in the Cohen-Macaulay fiber locus"]
lemma mem_cohenMacaulayFiberLocus (q : PrimeSpectrum S) :
    q ∈ cohenMacaulayFiberLocus R S ↔
      @Module.CohenMacaulay (fiberLocalRingAt R S q) _ _ _
        (fiberLocalRingAt R S q) _ Semiring.toModule :=
  Iff.rfl

attribute [simp] mem_cohenMacaulayFiberLocus

/-- The stratum where the local residue-field fiber is Cohen--Macaulay and has exact relative
dimension `d`. -/
@[stacks 00RH "Cohen-Macaulay fiber dimension stratum"]
def cohenMacaulayFiberDimensionStratum (d : ℕ) : Set (PrimeSpectrum S) :=
  cohenMacaulayFiberLocus R S ∩
    {q | relativeDimensionAt R S q = (d : WithBot ℕ∞)}

/-- Membership in a Cohen--Macaulay fiber dimension stratum is the conjunction of the
Cohen--Macaulay fiber condition and the exact relative-dimension equation. -/
@[stacks 00RH "membership in a Cohen-Macaulay fiber dimension stratum"]
lemma mem_cohenMacaulayFiberDimensionStratum (d : ℕ) (q : PrimeSpectrum S) :
    q ∈ cohenMacaulayFiberDimensionStratum R S d ↔
      q ∈ cohenMacaulayFiberLocus R S ∧
        relativeDimensionAt R S q = (d : WithBot ℕ∞) :=
  Iff.rfl

attribute [simp] mem_cohenMacaulayFiberDimensionStratum

end

namespace CohenMacaulayFiberDimensionStratum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [a : Algebra R S]
variable [hfinitePresentation : Algebra.FinitePresentation R S] [hflat : Module.Flat R S]

include hfinitePresentation hflat

end CohenMacaulayFiberDimensionStratum

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FinitePresentation R S] [Module.Flat R S]

end

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S]

end

end PrimeSpectrum
