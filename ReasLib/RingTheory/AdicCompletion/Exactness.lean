/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stagewise exactness of adic completion

This leaf records the map-level criteria for the canonical module completion
`AdicCompletion I`.  They only use the ideal-power quotient system, so no
Noetherian or finiteness hypotheses are imposed.
-/

@[expose] public section

universe u v w x

namespace AdicCompletion

variable {R : Type u} [CommRing R]
variable {K : Type v} [AddCommGroup K] [Module R K]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type x} [AddCommGroup N] [Module R N]

end AdicCompletion
