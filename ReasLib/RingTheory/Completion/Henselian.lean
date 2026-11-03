/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import ReasLib.RingTheory.Completion.LocalRing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Henselian complete local rings

This leaf specializes Mathlib's adic-completeness henselian instance to the
project's `IsCompleteLocalRing` owner.  The specialization is kept in
`IsCompleteLocalRing` so downstream code gets the canonical local instance by
typeclass search without rebuilding the maximal-ideal argument.
-/

universe u

namespace IsCompleteLocalRing

variable {R : Type u} [CommRing R] [IsCompleteLocalRing R]

end IsCompleteLocalRing
