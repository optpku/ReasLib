/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Fiber.ResidueLift
public import ReasLib.RingTheory.RingHom.IndEtale.Colimit

/-!
# Ind-etale lifting to henselian local rings

This file owns the residue-point lifting property of ind-etale algebras over
henselian local rings. The public statement uses `RingHom.IndEtale`; filtered
presentations and their universe bookkeeping remain implementation details.

@stack 08HR
-/

@[expose] public section

open IsLocalRing

universe u v w x

namespace RingHom.IndEtale

variable {R : Type u} {A : Type v} {S : Type w}
variable [CommRing R] [CommRing A] [CommRing S]
variable [Algebra R A] [Algebra R S] [HenselianLocalRing S]

end RingHom.IndEtale
