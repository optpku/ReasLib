/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Relative.QuasiFinite
public import ReasLib.RingTheory.LocalRing.ResidueField.Transcendence
public import ReasLib.RingTheory.MvPolynomial.NoetherNormalization.Prime

@[expose] public section

/-!
# Coordinate-normalized quasi-finite charts

This leaf owns the reusable source-facing conclusion of the relative Noether
normalization step.  The residue-field transcendence index is expressed through
`Ideal.ResidueField.trdegToNat`, which selects the canonical lying-over algebra
without forcing a competing ambient `Algebra` instance.
-/

open MvPolynomial

universe u v

namespace RelativeDimensionAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- Proof strategy: apply the quasi-finite polynomial localization owner, then
apply finite-variable Noether normalization over the residue field and spread
the resulting coordinate map across the two localizations. -/

/- Proof strategy: instantiate the preceding theorem with the canonical
`Ideal.ResidueField.trdegToNat` index and its defining equality. -/

end RelativeDimensionAt
