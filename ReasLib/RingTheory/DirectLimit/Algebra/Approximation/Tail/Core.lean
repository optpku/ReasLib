/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation
public import ReasLib.RingTheory.DirectLimit.Tail.Colimit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Core data for tails of directed algebra approximations

This leaf owns restriction of the source/target systems and of finite-type
approximation data to a cofinal tail.  Optional locality and essential-finite-
type transport is kept in `Tail.Properties`; colimit and base-change formulas
are separate leaves.
-/

@[expose] public section

universe u v

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Hom

variable {f : R →+* S}

end Hom

namespace FiniteType

variable {f : R →+* S}

end FiniteType

end Ring.DirectLimit.Algebra.Approximation
