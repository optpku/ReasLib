/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Open spectrum maps and going down

This leaf records the topological open-map criterion for the algebraic going-down property.
-/

@[expose] public section

universe u v

namespace Algebra.HasGoingDown

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A flat algebra over a commutative ring satisfies going down for prime ideals. -/
theorem of_flatModule [Module.Flat R S] : Algebra.HasGoingDown R S :=
  Algebra.HasGoingDown.of_flat

end Algebra.HasGoingDown
