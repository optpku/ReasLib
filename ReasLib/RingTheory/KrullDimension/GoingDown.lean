/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Ideal.GoingDown
public import ReasLib.RingTheory.KrullDimension.Fiber

@[expose] public section

/-!
# Local dimension formulas for going-down maps

@stack 00ON

This leaf packages the local Krull-dimension equalities induced by a
Noetherian algebra map with going down.
-/

universe u v

namespace Algebra.GoingDown

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsNoetherianRing R] [IsNoetherianRing S] [Algebra.HasGoingDown R S]

end Algebra.GoingDown
