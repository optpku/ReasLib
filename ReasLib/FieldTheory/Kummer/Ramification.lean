/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Kummer.Generator
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.TotalRamification
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import Mathlib.Algebra.CharP.MixedCharZero
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ramification of Kummer--Artin--Schreier presentations

This file owns the ramification classification of a Kummer--Artin--Schreier root presentation over
a mixed-characteristic DVR.  The fraction field and normalization are kept canonical, while the
residue-field alternative is bundled behind one reusable predicate.

@stack 09F3
-/

open Ideal IsLocalRing
open IsExtensionOfDiscreteValuationRings
open DVR.Field

universe u v

namespace KummerArtinSchreier.Ramification

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {p : ℕ} [Fact p.Prime] [MixedCharZero A p]
variable {L : Type v} [Field L] [Algebra A L] [Algebra (FractionRing A) L]
variable [IsScalarTower A (FractionRing A) L]

-- Proof strategy: unfold `HasInseparableResidue`; both sides use the same existential DVR witness
-- and the same proof-local normalization-extension instance.

-- Proof strategy: use `h.finiteDimensional`.  Affinely translate the generator to
-- `y = 1 + (1 - h.ζ) * h.z`; the quotient identity gives a radical equation `y ^ p = η`, and
-- primitivity of `h.ζ` gives the full Kummer factorization of `X ^ p - C η` in `L`.  The translated
-- generator still generates `L`, so its mapped minimal polynomial splits and the extension is
-- normal.  Mixed characteristic gives characteristic zero and hence separability; conclude with
-- `isGalois_iff`.

-- Proof strategy: install the finite-dimensional and Galois facts supplied by the root
-- presentation.  The radical presentation bounds the degree by the prime `p`, so it is `1` or
-- `p`.  In the degree-`p` case, apply the DVR fundamental ramification identity to the
-- normalization.  Split according to ramification index and separability of the residue extension:
-- `e = 1` with separable residue is unramified, `e = p` is totally ramified, and the remaining
-- `e = 1`, residue-degree-`p` branch supplies the DVR witness, weak unramifiedness, and purely
-- inseparable residue extension required by `HasInseparableResidue`.

-- Proof strategy: use the integral witness for `h.ξ` in the translated Kummer equation.  The
-- resulting monogenic normalization is finite etale over `A`, hence the field extension is
-- unramified.  Combine the prime-degree bound from the root presentation with the trivial case to
-- obtain precisely the displayed disjunction.

-- Proof strategy: evaluate the translated radical equation with the valuation normalized by `π`.
-- The unit numerator and `p ∤ n` force the ramification index to be divisible by `p`.  The
-- root-presentation degree is at most the prime `p`, so the degree and ramification index are both
-- `p`; apply the field-level total-ramification criterion using `hπ`.

-- Proof strategy: write `n = p * m`, scale the translated generator by `π ^ m`, and obtain an
-- integral equation whose reduction is `X ^ p - residue A a`.  Normalize the resulting integral
-- algebra.  The residue nonpower hypothesis makes this reduction irreducible and purely
-- inseparable of degree `p`, while the scaled equation keeps ramification index one.  Package the
-- normalization DVR witness, the maximal-ideal equality giving `WeaklyUnramified`, and the residue
-- finrank computation into `HasInseparableResidue`.

end KummerArtinSchreier.Ramification
