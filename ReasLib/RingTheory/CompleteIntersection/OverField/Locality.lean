/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Localization
public import ReasLib.RingTheory.CompleteIntersection.OverField.Comparison
public import ReasLib.RingTheory.CompleteIntersection.OverField

@[expose] public section

/-!
# Locality for Complete Intersections over a Field

This leaf records the elementary transport and finite principal-open gluing
principles for `IsLocalCompleteIntersection`.  They belong to the owner
predicate rather than to a later application such as syntomicity.
-/

universe u v w

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {A : Type v} [CommRing A] [Algebra k A]

section FiniteType

variable {S : Type w} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]

end FiniteType

end IsLocalCompleteIntersection
