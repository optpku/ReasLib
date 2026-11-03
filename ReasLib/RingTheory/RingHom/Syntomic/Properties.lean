/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Syntomic.AtPrime
public import ReasLib.RingTheory.RingHom.Syntomic.BaseChange
public import ReasLib.RingTheory.RingHom.Syntomic.Composition

@[expose] public section

/-!
# Principal-Open Stability of Syntomic Ring Homomorphisms

This leaf exposes the forward target-localization interface that complements
the descent witnesses in `Syntomic.Localization`.  It is kept separate from
the individual stability leaves so that generic local-property consumers can
import these bridges without creating an import cycle.

@stack 00SO
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace HasLocalCompleteIntersectionFibers

end HasLocalCompleteIntersectionFibers

namespace Syntomic

end Syntomic

end RingHom
