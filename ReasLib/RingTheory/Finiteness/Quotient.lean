/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Finite presentation of ideal quotients

This leaf owns the module-theoretic finite-presentation criterion for a quotient
of a commutative ring by an ideal.  It is independent of any particular
projectivity or flatness application.
-/

@[expose] public section

universe u

namespace Module.FinitePresentation

variable {R : Type u} [CommRing R]

end Module.FinitePresentation
