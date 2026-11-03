/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flat.Localization.AtPrime.Fiber
public import ReasLib.RingTheory.Flatness.Nilpotent

/-!
# Nilpotent Fiber Flatness

This sibling leaf combines the nilpotent quotient criterion with the independent prime-fiber
localization criterion.  Keeping the composition here avoids a reverse dependency from the
prime-local leaf to the nilpotent flatness owner.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace RingHom.Flat.Nilpotent

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable [AddCommGroup M] [Module S' M]
variable {I : Ideal R}

end RingHom.Flat.Nilpotent
