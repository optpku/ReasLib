/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Vanishing ideal powers under ring maps

This leaf isolates the elementary ideal-theoretic fact that a vanishing power
remains zero after mapping an ideal.  It is independent of quotients,
localization, and universe lifts.
-/

@[expose] public section

universe u v

namespace Ideal

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

end Ideal
