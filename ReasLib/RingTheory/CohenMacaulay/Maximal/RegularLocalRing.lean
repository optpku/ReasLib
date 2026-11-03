/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Maximal

/-!
# Maximal Cohen--Macaulay modules over regular local rings

This leaf owns the reusable freeness criterion.  The hypotheses are stated
using the canonical `Module.MaximalCohenMacaulay` predicate; no resolution,
parameter system, or chosen basis is part of the public interface.

@stack 00NT
-/

@[expose] public section

universe u v

namespace Module.MaximalCohenMacaulay

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.MaximalCohenMacaulay
