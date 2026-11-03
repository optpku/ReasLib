/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import ReasLib.RingTheory.CompleteIntersection.OverField.AtPrime

@[expose] public section

/-!
# Complete Intersections over Field Extensions

This leaf owns preservation and reflection of the field-relative local
complete-intersection condition under tensor-product base change.

@stack 00SI
@stack 00SJ
-/

open scoped TensorProduct

universe u v w

namespace IsLocalCompleteIntersection

variable {k : Type u} {K : Type v} {S : Type w}
variable [Field k] [Field K] [CommRing S]
variable [Algebra k K] [Algebra k S]

end IsLocalCompleteIntersection

namespace Algebra.IsCompleteIntersectionOver

variable {k : Type u} {K : Type v} {S : Type w}
variable [Field k] [Field K] [CommRing S]
variable [Algebra k K] [Algebra k S] [Algebra.FiniteType k S]

end Algebra.IsCompleteIntersectionOver
