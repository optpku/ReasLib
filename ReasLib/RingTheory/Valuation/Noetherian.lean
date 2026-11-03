/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Noetherian Valuation Rings

@stack 00II

This leaf records the Noetherian dichotomy for a valuation domain.  The result
is a theorem, not an instance: the disjunction is a derived classification and
must not influence typeclass search.
-/

@[expose] public section

universe u

namespace ValuationRing

end ValuationRing
