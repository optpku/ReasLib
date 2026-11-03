/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped

@[expose] public section

/-!
# Quotienting an algebra map by an ideal of the base

This file supplies the map induced by an algebra homomorphism after extending
one ideal of the base ring.  The quotient algebra and scalar-tower instances
are the canonical instances from `Mathlib.RingTheory.Ideal.Over`.
-/

universe u v w

namespace AlgHom

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

namespace BaseIdeal

end BaseIdeal

namespace BaseIdeal

end BaseIdeal

end AlgHom
