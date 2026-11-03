/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.CompleteIntersection.Local
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import ReasLib.RingTheory.EssentialFiniteness.Basic

@[expose] public section

/-!
# Comparing Complete-Intersection Notions over a Field

@stack 00SF

This leaf relates the field-relative complete-intersection predicates to the intrinsic predicates
on local rings and Noetherian rings.
-/

universe u v w

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]

namespace Algebra.IsCompleteIntersectionOver

end Algebra.IsCompleteIntersectionOver

namespace IsLocalCompleteIntersection

end IsLocalCompleteIntersection

namespace Algebra.IsCompleteIntersectionOver

variable {T : Type v} [CommRing T] [Algebra k T] [IsLocalRing T]
variable [Algebra.EssFiniteType k T]

end Algebra.IsCompleteIntersectionOver
