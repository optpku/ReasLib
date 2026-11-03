/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring finiteness of directed approximations

This leaf contains only consequences of the ring-level `FiniteType`
approximation data.  Module finiteness is owned by
`Approximation.Module.Finiteness`.
-/

@[expose] public section

universe u v

namespace Ring.DirectLimit.Algebra.Approximation.FiniteType

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

end Ring.DirectLimit.Algebra.Approximation.FiniteType
