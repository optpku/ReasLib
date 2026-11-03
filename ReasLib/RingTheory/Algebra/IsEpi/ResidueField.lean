/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.IsEpi
public import ReasLib.RingTheory.RingHom.Fiber.ResidueField

@[expose] public section

/-!
# Fibers and residue fields of algebra epimorphisms

This leaf owns the prime-spectrum and residue-field consequences of
`Algebra.IsEpi`. The statements use the canonical map of residue fields at a
target prime and do not choose any auxiliary local algebra instances.

@stack 04VW
-/

universe u v

namespace Algebra.IsEpi

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.IsEpi R S]

namespace ResidueField

end ResidueField

end Algebra.IsEpi
