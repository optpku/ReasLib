/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps to dominating valuation subrings

This leaf packages two canonical domination interfaces: the codomain restriction of a map into a
field when its local range is contained in a valuation subring, and the valuation subring induced
by a discrete valuation ring in its fraction field.  The constructions are independent of affine
blowups and provide the reusable interfaces for domination arguments.
-/

@[expose] public section

universe u v w

namespace ValuationSubring

variable {R : Type u} {K : Type v} [CommRing R] [Field K]

section Dvr

variable {A : Type w} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Algebra A K] [IsFractionRing A K]

/-- The valuation subring of a fraction field canonically induced by a discrete valuation ring.

The construction uses the adic valuation of the maximal ideal of `A`; it is deliberately exposed
as a named datum so downstream arguments can share the same fraction-field model. -/
@[stacks 00PH "valuation subring induced by a discrete valuation ring"]
noncomputable def ofDvr : ValuationSubring K :=
  ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring

end Dvr

section DvrDomination

variable {A : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field L] [Algebra A L] [IsFractionRing A L]

end DvrDomination

variable [IsLocalRing R]

/-- Regard a map to a field as a map to a valuation subring containing its local range. -/
@[stacks 052M "map to a dominating valuation subring"]
def mapOfRangeLe
    (f : R →+* K) (A : ValuationSubring K)
    (hA : LocalSubring.range f ≤ A.toLocalSubring) : R →+* A :=
  f.codRestrict A.toSubring
    (fun r => hA.1 (show f r ∈ (LocalSubring.range f).toSubring from ⟨r, rfl⟩))

section Local

end Local

section Algebra

variable [Algebra R K]

/-- The canonical algebra map with codomain restricted to a dominating valuation subring. -/
@[stacks 052M "algebra map to a dominating valuation subring"]
def algebraMapOfRangeLe
    (A : ValuationSubring K)
    (hA : LocalSubring.range (algebraMap R K) ≤ A.toLocalSubring) : R →+* A :=
  mapOfRangeLe (algebraMap R K) A hA

/-- View a valuation subring containing the image of `R` as an `R`-subalgebra of the field. -/
@[stacks 052M "dominating valuation subring as a subalgebra"]
def subalgebraOfRangeLe
    (A : ValuationSubring K)
    (hA : LocalSubring.range (algebraMap R K) ≤ A.toLocalSubring) : Subalgebra R K where
  __ := A.toSubring
  algebraMap_mem' := fun r =>
    hA.1 (show algebraMap R K r ∈ (LocalSubring.range (algebraMap R K)).toSubring from ⟨r, rfl⟩)

end Algebra

end ValuationSubring

namespace LocalSubring

variable {R : Type u} {A : Type v} {L : Type w}
variable [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
variable [CommRing L] [Nontrivial L]

variable [Algebra R A] [Algebra A L] [Algebra R L] [IsScalarTower R A L]

end LocalSubring
