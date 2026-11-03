/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weak association over a local ring

The maximal ideal of a local ring is weakly associated to a module exactly
when it is an associated prime of that module.
-/

universe u v

namespace Ideal.IsWeaklyAssociatedToModule.Local

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.IsWeaklyAssociatedToModule.Local

end
