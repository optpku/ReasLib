/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Integral.Decomposition
public import ReasLib.RingTheory.RingHom.Fiber.PurelyInseparable

@[expose] public section

/-!
# Purely inseparable residue fields of integral decompositions

This file records the refinement in which every selected factor residue map
of an integral product decomposition is purely inseparable.
-/

universe u v

namespace PrimeSpectrum.IntegralDecomposition

/-- Every selected factor residue-field map in `D` is purely inseparable. -/
def HasPurelyInseparableResidueFields
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    {S : Type v} [CommRing S] [Algebra R S]
    (D : IntegralDecomposition p S) : Prop :=
  ∀ i, (D.factorResidueMap i).IsPurelyInseparable

end PrimeSpectrum.IntegralDecomposition
