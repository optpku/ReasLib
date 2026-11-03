/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField.FieldExtension
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

@[expose] public section

/-!
# Syntomic Algebras over a Field

This leaf connects field-relative local complete intersections to the
ring-homomorphism fiber and syntomic predicates.
-/

universe u v

namespace IsLocalCompleteIntersection

variable {k : Type u} [Field k]
variable {A : Type v} [CommRing A] [Algebra k A]

end IsLocalCompleteIntersection
