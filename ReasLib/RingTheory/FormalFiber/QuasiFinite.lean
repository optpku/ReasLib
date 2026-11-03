/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.FormalFiber.PRing

@[expose] public section

/-!
# Quasi-finite transfer of formal-fiber properties

The statements distinguish a local ring having property `P` on its own formal fibers from that
local ring being a `P`-ring.  This distinction is essential for the primewise transfer theorem.

@stack 0BIT
-/

universe u

namespace FieldAlgebraProperty.QuasiFiniteAt

variable (P : FieldAlgebraProperty.{u, u})
variable [P.EssFiniteTypeBaseChange] [P.IsLocal]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable [IsNoetherianRing R] [Algebra.FiniteType R S]

end FieldAlgebraProperty.QuasiFiniteAt

namespace IsPRing

end IsPRing
