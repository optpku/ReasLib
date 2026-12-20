/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.QuasiFinite.Decomposition
public import ReasLib.RingTheory.RingHom.Fiber.PurelyInseparable

@[expose] public section

/-!
# Purely inseparable residue fields in quasi-finite decompositions

@stack 00UL

The condition is stated for the canonical residue-field maps owned by the
decomposition, without installing competing residue-field algebra instances.
-/

universe u v

namespace PrimeSpectrum.QuasiFiniteDecomposition

/-- Every selected finite factor has purely inseparable residue field over the
selected base prime. -/
@[stacks 00UL "purely inseparable residue fields of a quasi-finite decomposition"]
def HasPurelyInseparableResidueFields
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    {S : Type v} [CommRing S] [Algebra R S]
    (D : QuasiFiniteDecomposition p S) : Prop :=
  ∀ i, (D.factorResidueMap i).IsPurelyInseparable

end PrimeSpectrum.QuasiFiniteDecomposition
