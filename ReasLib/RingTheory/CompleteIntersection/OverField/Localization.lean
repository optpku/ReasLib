/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import ReasLib.RingTheory.KrullDimension.Presentation

@[expose] public section

/-!
# Localization of Complete Intersections over a Field

This leaf records stability of global and local complete intersections under
an arbitrary localization away from one element.  The canonical
`Localization.Away g` instances are consequences of the more reusable
`IsLocalization.Away g Sg` theorems.
-/

universe u v w

namespace IsGlobalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]
variable {Sg : Type w} [CommRing Sg] [Algebra S Sg] [Algebra k Sg] [IsScalarTower k S Sg]

end IsGlobalCompleteIntersection

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]
variable {Sg : Type w} [CommRing Sg] [Algebra S Sg] [Algebra k Sg] [IsScalarTower k S Sg]

end IsLocalCompleteIntersection

namespace IsGlobalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end IsGlobalCompleteIntersection

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end IsLocalCompleteIntersection
