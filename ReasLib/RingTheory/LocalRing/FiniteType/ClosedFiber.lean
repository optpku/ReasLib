/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

@[expose] public section

open IsLocalRing

/-!
# Closed fibers of finite fraction-field extensions

For a one-dimensional Noetherian local domain, this leaf collects the
closed-fiber consequences of a finite-dimensional extension of fraction
fields. The owner is `Ideal.primesOver`: the conclusions concern a selected
prime in, or the whole set of primes in, the closed fiber rather than a
particular textbook construction of that fiber.
-/

namespace Ideal.PrimesOver

universe u v

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
variable [IsLocalRing R] [IsNoetherianRing R] [Algebra R S]
variable [Algebra (FractionRing R) (FractionRing S)]
variable [IsScalarTower R (FractionRing R) (FractionRing S)]
variable [FiniteDimensional (FractionRing R) (FractionRing S)]

/- Proof strategy: combine the one-dimensional height bound for primes in the
closed fiber with the canonical maximality criterion for primes of height zero. -/

/- Proof strategy: derive a finite-height bound for every closed-fiber prime,
then use the finite-primes-over theorem for a Noetherian one-dimensional base. -/

/- Proof strategy: apply finite generation of the residue-field fiber to the
finite closed-fiber extension, keeping the induced residue algebra scoped. -/

end Ideal.PrimesOver

namespace IsLocalRing.ResidueField

universe u v

/- Proof strategy: instantiate the previous closed-fiber residue-field result
at the maximal ideal of `S`, using `IsLocalHom` to identify the lying-over prime. -/

end IsLocalRing.ResidueField
