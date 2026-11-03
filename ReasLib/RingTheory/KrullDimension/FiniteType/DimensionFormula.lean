/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.LocalRing.ResidueField.Transcendence
public import ReasLib.RingTheory.Localization.FractionRing.Transcendence

@[expose] public section

/-!
# Dimension formula for finite-type domain maps

This leaf owns the prime-spectrum forms of the dimension formula for an
injective finite-type map of domains. The point `q : PrimeSpectrum S` is the
canonical owner of its contracted prime and residue-field extension; the
fraction-field contribution is encapsulated by
`FractionRing.trdegNatOf` so consumers do not choose a
fraction-field algebra instance.
-/

namespace PrimeSpectrum

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S]

/- Proof strategy: apply the finite-type height formula at `q`, identify the
contracted residue extension with `Ideal.ResidueField.trdeg`, and rewrite the
generic term through `FractionRing.trdegNatOf`. -/

/- Proof strategy: invoke the universally catenary dimension formula and use
the same named residue-field and fraction-ring transcendence-degree bridges. -/

end PrimeSpectrum

namespace Ideal.ResidueField.DimensionFormula

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Algebra (FractionRing R) (FractionRing S)]
  [IsScalarTower R (FractionRing R) (FractionRing S)]

/- Proof strategy: package `p` and `q` as the contracted prime-spectrum point,
apply the canonical inequality, then rewrite lying-over and the selected raw
fraction-field algebra in the source-facing conclusion. -/

end Ideal.ResidueField.DimensionFormula
