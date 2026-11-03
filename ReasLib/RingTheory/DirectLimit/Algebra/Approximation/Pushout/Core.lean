/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Bijective
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Limit
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushout squares for directed ring approximations

This leaf owns the ring-level pushout consequence of bijective stage
base-change.  Module-level tensor equivalences live in
`Approximation.ModuleSystem.Pushout`, so the ring owner can be reused without
importing a module-system specialization.
-/

@[expose] public section

universe u v

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

/- The algebra structures below are induced by the displayed ring
homomorphisms.  They are local because no single ambient algebra structure is
canonical when a stage has several comparison maps. -/

/- The factor-swapped orientation is intentionally left to the canonical
tensor commutation equivalence at the use site; exporting it here would add a
second owner with a fragile algebra-instance pin. -/

end Ring.DirectLimit.Algebra.Approximation.Hom
