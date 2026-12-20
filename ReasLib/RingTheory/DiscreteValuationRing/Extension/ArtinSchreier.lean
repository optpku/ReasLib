/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.FieldTheory.ArtinSchreier
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Residue
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.TotalRamification
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Artin--Schreier ramification over a discrete valuation ring

The source-facing generator is bundled explicitly, while the ramification alternatives use the
field-model owners `DVR.Field.IsUnramified` and `DVR.Field.IsTotallyRamified`.  The residue branch
keeps the normalization DVR as an existential witness, so no noncanonical normalization instance
is registered globally.

@stack 09F0
-/

open Ideal IsLocalRing
open IsExtensionOfDiscreteValuationRings
open scoped IntermediateField

universe u v w

namespace DVR.ArtinSchreier

section

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
variable [IsScalarTower A K L]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The explicit root and generator data for an Artin--Schreier extension with parameter `ξ`. -/
@[stacks 09F0 "Artin--Schreier generator data"]
structure Generator (ξ : K) where
  /-- The chosen Artin--Schreier root. -/
  root : L
  /-- The defining equation of the chosen root. -/
  equation : root ^ p - root = algebraMap K L ξ
  /-- The chosen root generates the ambient field over `K`. -/
  generates : IntermediateField.adjoin K ({root} : Set L) = ⊤

namespace Generator

-- Proof strategy: assemble the conjunction from `h.equation` and `h.generates`.

-- Proof strategy: the chosen root is integral over `K` because it satisfies the monic polynomial
-- `X ^ p - X - C ξ`; combine finiteness of the simple adjoin with `h.generates` to transport the
-- finite-dimensional instance to `L`.

end Generator

namespace ResidueCase

-- Proof strategy: unfold `ResidueCase` and return the supplied existential witness and its three
-- conjuncts unchanged.

end ResidueCase

end

section Canonical

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {L : Type w} [Field L] [Algebra A L] [Algebra (FractionRing A) L]
variable [IsScalarTower A (FractionRing A) L]
variable {p : ℕ} [Fact p.Prime] [CharP (FractionRing A) p]

-- Proof strategy: first prove the generated Artin--Schreier extension Galois and split its degree
-- into `1` or the prime `p`.  In degree `p`, apply the fundamental identity for primes above the
-- maximal ideal.  Prime factorization of `p` leaves: unramified branches, one totally ramified
-- branch, or one weakly-unramified branch whose residue extension has degree `p`; split the latter
-- residue extension into separable versus purely inseparable to obtain exactly the four cases.

-- Proof strategy: project the first component of `classify h` (or use the standard
-- Artin--Schreier normality and separability argument directly).

-- Proof strategy: project the second component of `classify h`.

-- Proof strategy: write `ξ` as an element of `A`.  The chosen root then satisfies a monic
-- Artin--Schreier polynomial over `A`; its derivative is `-1`, so the monogenic algebra is etale.
-- Identify that algebra with the normalization and obtain unramified branches.  Apply
-- `ramificationAlternatives h`; the totally ramified and inseparable-residue cases collapse to
-- degree one, leaving precisely the displayed alternatives.

-- Proof strategy: inspect `ramificationAlternatives h`.  Transport the equation to each DVR
-- branch and normalize the pole as a unit divided by a uniformizer to exponent `n * e`.  For every
-- non-totally-ramified alternative, `e = 1` and the Artin--Schreier pole calculation forces
-- `p ∣ n`, contradicting `hndiv`; degree one is excluded by the same valuation equation.

-- Proof strategy: apply `ramificationAlternatives h`.  Scale a root by `π ^ (n / p)` and reduce
-- its equation in each of the degree-one, unramified, and totally ramified branches; separability
-- and the branch residue maps would make `residue A a` a `p`th power, contradicting `ha`.
-- Therefore only the weakly-unramified purely inseparable residue branch remains.

end Canonical

end DVR.ArtinSchreier

end
