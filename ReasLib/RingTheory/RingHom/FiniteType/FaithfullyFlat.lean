/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Descent
import ReasLib.RingTheory.RingHom.FaithfullyFlat.Approximation


/-!
# Faithfully flat descent of finiteness

This module re-exports faithfully flat descent for finite type and finitely presented algebras
and for finitely generated modules. For example, if `T` is faithfully flat over `R` and
`T ⊗[R] A` is of finite type over `T`, then `A` is of finite type over `R`.
-/

@[expose] public section

universe u v w

namespace RingHom.FiniteType

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable {f : R →+* A} {g : A →+* B}

end RingHom.FiniteType
