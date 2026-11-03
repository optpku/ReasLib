/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.CompleteIntersection.OverField.Localization

@[expose] public section

/-!
# Cohen-Macaulay Complete Intersections over a Field

The intrinsic local-complete-intersection predicate is the owner of the
Cohen-Macaulay consequence.  No presentation choice or localization witness
is exposed to downstream users.
-/

universe u v

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end IsLocalCompleteIntersection
