/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Composition
public import ReasLib.RingTheory.RingHom.Syntomic.Localization

@[expose] public section

/-!
# Composition of Syntomic Ring Homomorphisms

This leaf owns composition and the corresponding generic stability witness for
the intrinsic `RingHom.Syntomic` predicate.
-/

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} {S' : Type w}
variable [CommRing R] [CommRing S] [CommRing S']

namespace Syntomic

end Syntomic

end RingHom
