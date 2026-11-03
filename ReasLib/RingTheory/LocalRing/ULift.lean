/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.RingHom.ULift

/-!
# Universe Lifts of Local Rings

This leaf owns the canonical local-ring instance and local-hom transport for
universe lifts.  They are structural consequences of the `ULift` ring
equivalence, not chapter-specific comparison data.
-/

@[expose] public section

universe u v w

namespace ULift

variable {R : Type u} {S : Type v} [CommSemiring R] [Semiring S] [Algebra R S]

end ULift

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom
