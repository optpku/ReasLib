/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Idempotents
public import ReasLib.Algebra.Group.Idempotent.Map
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Idempotents Modulo Locally Nilpotent Ideals

Idempotents lift uniquely across a ring homomorphism with locally nilpotent kernel.  The
map-level results are the reusable core; the quotient results are their standard specialization.
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [Ring S]

end RingHom

namespace Ideal.IsLocallyNilpotent

variable {R : Type u} [CommRing R]

end Ideal.IsLocallyNilpotent
