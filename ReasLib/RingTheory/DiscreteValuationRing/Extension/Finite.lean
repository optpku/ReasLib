/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Valuation.Extension.Finite
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Residue
public import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite extensions of discrete valuation rings

This leaf owns the finite-residue and `e * f` comparison statements for an extension of
discrete valuation rings. The valuation-ring inequality remains in
`ReasLib.RingTheory.Valuation.Extension.Finite`; this file supplies the DVR-facing specialization
and the small value-group bridges used by the height-one localization files.

@stack 09E5
-/

universe u v

open Ideal IsLocalRing

-- Local instance justification (defeq pin): use the canonical fraction-field algebra and scalar
-- tower only while specializing the valuation-ring statements to the DVR fraction fields.
attribute [local instance]
  FractionRing.liftAlgebra
  FractionRing.isScalarTower_liftAlgebra

namespace IsExtensionOfDiscreteValuationRings

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]

local notation "K[A]" => FractionRing A
local notation "K[B]" => FractionRing B

-- Proof strategy: specialize
-- `IsExtensionOfValuationRings.finiteDimensional_residueField` to the canonical valuation-ring
-- structures on `A` and `B`, using the pinned fraction-field algebra and scalar tower above.

-- Proof strategy: identify the DVR ramification index with the exponent by which the source
-- value-group generator maps to the target generator, then compare the resulting cyclic subgroup
-- index with `IsExtensionOfValuationRings.ramificationIndex`.

-- Proof strategy: with uniformizer generators, the map of value groups is multiplication by the
-- positive DVR ramification index. It is bijective exactly when this index is one; adjoining zero
-- preserves this criterion.

-- Proof strategy: start from
-- `IsExtensionOfValuationRings.ramificationIndex_mul_residueDegree_le_finrank`, rewrite the
-- valuation residue degree using `residueDegree_eq_finrank`, apply
-- `valuationRing_ramificationIndex_le`, and eliminate `⊤` from the finite `ℕ∞` quantities before
-- casting the inequality back to `ℕ`.

end

end IsExtensionOfDiscreteValuationRings

/- The following root-level bridges retain the argument shape consumed by the localization files.
They are mathematical value-group/unit statements, not chapter-local data owners. -/

-- Proof strategy: unfold `MonoidWithZeroHom.valueGroup` as the range of the induced map on units,
-- extract a source unit from `hγ`, and use `Units.ext` to turn the range equality into the stated
-- equality of units.

-- Proof strategy: identify `B` with the integer ring of its canonical discrete valuation on
-- `FractionRing B`, apply `Valuation.Integers.isUnit_iff_valuation_eq_one` to `hz`, and transport
-- the resulting unit through the canonical fraction-ring algebra map.
