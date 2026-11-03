/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective modules over local rings

This leaf owns the arbitrary-projective local freeness theorem. It is intentionally a named
explicit-proof theorem rather than an instance: freeness of an arbitrary projective module is a
strong result that should be requested by a proof which has established projectivity.
-/

@[expose] public section

universe u v

namespace Module.Projective

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

